import Cake.NearCubic.LineChart
import Cake.NearCubic.Gather

/-! Minting the comparable whole slots of §3 with ordinary scalar queries.
Cuts are specified on the original chart by the previous reading plus one
quota. All losing candidate marks are free to fall anywhere on a plateau. -/
namespace Cake.NearCubic.Slots
open Physical Dialogue Finset
open Classical
noncomputable section

variable {n : ℕ} [NeZero n]

structure Slice (n : ℕ) where
  left : ℝ
  right : ℝ
  prev : Fin n → ℝ
  next : Fin n → ℝ

def Slice.cost (F : Fin n → ℝ) (s : Slice n) (i : Fin n) := F i - (s.next i - s.prev i)

private def firstMark (xs : Fin n → ℝ) : Fin n :=
  (exists_min_image univ xs univ_nonempty).choose

private theorem firstMark_le (xs : Fin n → ℝ) (i : Fin n) : xs (firstMark xs) ≤ xs i :=
  (exists_min_image univ xs univ_nonempty).choose_spec.2 i (mem_univ i)

/-- The operation depends solely on the recorded ledger, past readings and
scalar replies. Each of the `k` slots takes at most `2*n` queries. -/
def mint (C : List (Cell n)) (F : Fin n → ℝ) :
    ℕ → ℝ → (Fin n → ℝ) → Dialogue (Fin n) (List (Slice n))
  | 0,_,_ => .ret []
  | k+1,x,prev =>
    (gather n (fun i => mark i C (prev i + F i))).bind fun marks =>
    let y := marks (firstMark marks)
    (gather n (fun i => readPrefix i C y)).bind fun next =>
    (mint C F k y next).bind fun rest => .ret (⟨x,y,prev,next⟩ :: rest)

inductive Minted (value : Fin n → ℝ → ℝ) (F : Fin n → ℝ) :
    ℝ → (Fin n → ℝ) → List (Slice n) → Prop where
  | nil (x v) : Minted value F x v []
  | cons {x y prev next rest}
      (strict : x < y) (sound : ∀ i, next i = value i y)
      (cap : ∀ i, next i-prev i ≤ F i) (nn : ∀ i, 0 ≤ next i-prev i)
      (wins : ∃ i, next i-prev i = F i) (tail : Minted value F y next rest) :
      Minted value F x prev (⟨x,y,prev,next⟩ :: rest)

theorem mint_checked (v : Fin n → Valuation) (C : List (Cell n)) (sound : Sound v C)
    (F : Fin n → ℝ) (positive : ∀ i, 0 < F i) (k : ℕ) (x : ℝ) (prev : Fin n → ℝ)
    (recorded : ∀ i, prev i = chartPrefix (v i) C x)
    (room : ∀ i, prev i + (k : ℝ)*F i ≤ total i C) :
    Checked v (fun out => out.length = k ∧ Minted (fun i => chartPrefix (v i) C) F x prev out)
      (2*n*k) (mint C F k x prev) := by
  induction k generalizing x prev with
  | zero => exact .ret ⟨rfl,.nil ..⟩
  | succ k ih =>
    have fits (i) : prev i + F i ≤ total i C := by
      have hi := room i
      rw [Nat.cast_succ,add_mul,one_mul] at hi
      linarith [mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ)) (positive i).le]
    have marks := gather_checked v n 1 (fun i => mark i C (prev i+F i)) _
      (fun i => mark_checked v i C sound _ (by linarith [recorded i,prefix_nonneg (v i) C x,positive i]) (fits i))
    simp only [Nat.mul_one] at marks
    rw [show 2*n*(k+1) = n+(n+2*n*k) by ring]
    apply marks.bind
    intro xs hxs
    let r := firstMark xs
    let y := xs r
    have last : chartPrefix (v r) C y = prev r + F r := (hxs r).2
    have xy : x < y := by
      by_contra! h
      have poor := prefix_mono (v r) C h
      linarith [recorded r,positive r]
    have reads := gather_checked v n 1 (fun i => readPrefix i C y) _
      (fun i => readPrefix_checked v i C sound y)
    simp only [Nat.mul_one] at reads
    apply reads.bind
    intro next hn
    have cap (i) : next i - prev i ≤ F i := by
      have le := prefix_mono (v i) C (firstMark_le xs i)
      rw [(hxs i).2] at le
      rw [hn i]; linarith
    have smaller (i) : next i + (k : ℝ)*F i ≤ total i C := by
      have hi := room i
      rw [Nat.cast_succ,add_mul,one_mul] at hi
      linarith [cap i]
    have ready := ih y next hn smaller
    simpa using ready.bind (fun rest => Dialogue.ret (⟨x,y,prev,next⟩ :: rest)) (n := 0)
      (p' := fun out : List (Slice n) => out.length = k+1 ∧
        Minted (fun i => chartPrefix (v i) C) F x prev out) (by
        rintro rest ⟨length,trace⟩
        apply Checked.ret
        refine ⟨by simp [length],.cons xy hn cap ?_ ⟨r,?_⟩ trace⟩
        · intro i; rw [hn i,recorded i]; exact sub_nonneg.mpr (prefix_mono (v i) C xy.le)
        · rw [hn r,last]; ring)

/-- In every minted column the costs are nonnegative, and at least one buyer
pays exactly zero. The slices are realized by consecutive chart prefixes. -/
theorem Minted.costs {value : Fin n → ℝ → ℝ} {F : Fin n → ℝ} {x prev out}
    (h : Minted value F x prev out) :
    ∀ s ∈ out, (∀ i, 0 ≤ s.cost F i ∧ s.cost F i ≤ F i) ∧ ∃ i, s.cost F i = 0 := by
  induction h with
  | nil => simp
  | @cons x y prev next rest xy sound cap nn win tail ih =>
    rintro s hs
    rcases List.mem_cons.mp hs with rfl|hm
    · obtain ⟨i,hi⟩ := win
      exact ⟨fun j => ⟨sub_nonneg.mpr (cap j),sub_le_self _ (nn j)⟩,i,sub_eq_zero.mpr hi.symm⟩
    · exact ih s hm

def finalRead (start : Fin n → ℝ) : List (Slice n) → Fin n → ℝ
  | [] => start
  | s :: ss => finalRead s.next ss

theorem Minted.sum_cost {value : Fin n → ℝ → ℝ} {F : Fin n → ℝ} {x prev out}
    (h : Minted value F x prev out) (i : Fin n) :
    (out.map fun s => s.cost F i).sum =
      (out.length : ℝ)*F i - (finalRead prev out i-prev i) := by
  induction h with
  | nil => simp [finalRead]
  | cons _ _ _ _ _ _ ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,finalRead]
    rw [ih]
    unfold Slice.cost
    ring

theorem checked_post {i X : Type*} {v : i → Valuation} {P Q : X → Prop}
    {d : Dialogue i X} {k : ℕ} (proof : Checked v P k d) (post : ∀ x, P x → Q x) : Checked v Q k d := by
  induction proof with
  | ret h => exact .ret (post _ h)
  | ask _ ih => exact .ask ih

/-- In bank units the leftover has exactly the sum of the per-slot costs. -/
theorem mint_bank (v : Fin n → Valuation) (C : List (Cell n)) (sound : Sound v C)
    {k : ℕ} (hk : 0 < k) (bank : ∀ i, 0 < total i C) :
    let F := fun i => total i C/(k : ℝ)
    Checked v (fun out => out.length = k ∧ Minted (fun i => chartPrefix (v i) C) F 0 (fun _ => 0) out ∧
      ∀ i, total i C - finalRead (fun _ => 0) out i = (out.map fun s => s.cost F i).sum)
      (2*n*k) (mint C F k 0 (fun _ => 0)) := by
  let F := fun i => total i C/(k : ℝ)
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have whole (i) : (k : ℝ)*F i = total i C := by dsimp [F]; field_simp
  have checked := mint_checked v C sound F (fun i => div_pos (bank i) hk') k 0 (fun _ => 0)
    (fun i => (prefix_zero (v i) C).symm) (fun i => by rw [zero_add,whole])
  apply checked_post checked
  rintro out ⟨sz,trace⟩
  refine ⟨sz,trace,?_⟩
  intro i; rw [trace.sum_cost,sz,whole,sub_zero]

end
end Cake.NearCubic.Slots
