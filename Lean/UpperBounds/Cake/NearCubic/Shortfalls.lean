import Cake.NearCubic.Invoices
import Cake.NearCubic.CrossRead
import Cake.NearCubic.ProofRules

/-! The actual trial's worst open comparison in every row, the exact
private-interval experiment on this comparison, and the resulting complete
shortfall witness list. Quantitative costs depend on the number of debit
occurrences at one label, not on the number of open comparisons. -/
namespace Cake.NearCubic.Shortfalls
open Physical Pricing Trial Witness Invoices Matching CrossRead
noncomputable section
variable {n m : ℕ}

/-- Select one actual open maximizer per buyer entirely from the paid table. -/
def worst (G : Fin n → Fin n → Prop) (a : Fin n → Fin n → ℝ) (o : Fin n) (i : Fin n) : Fin n := by
  classical
  exact if h : (Finset.univ.filter (G i)).Nonempty then Classical.choose ((Finset.univ.filter (G i)).exists_max_image (a i) h) else o

private theorem worst_spec (G : Fin n → Fin n → Prop) (a : Fin n → Fin n → ℝ) (o i : Fin n) (io : G i o) :
    let j := worst G a o i
    G i j ∧ ∀ h, G i h → a i h ≤ a i j := by
  classical
  let S := Finset.univ.filter (G i)
  have ok : S.Nonempty := ⟨o,by simp [S,io]⟩
  obtain ⟨inc,maximal⟩ := Classical.choose_spec (S.exists_max_image (a i) ok)
  dsimp only [S] at ok
  simp only [worst,dif_pos ok]
  exact ⟨(Finset.mem_filter.mp inc).2,fun h hh => maximal _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)⟩

def nullPiece (p : PrivateParent n) : Piece (PrivateParent n) := ⟨p,origin,origin⟩

def spotRow (G : Fin n → Fin n → Prop) (M : Menu n m) (r i : Fin n) (x : Fin n → Fin m → ℝ)
    (tab : Fin n → Fin m → Invoice) (cuts : CutTable n) (o : Equiv.Perm (Fin n)) (fixed : Fin n → Fin n → ℝ)
    (template : List (Cell n)) (parents : Fin n → List (Cell n)) (other : PrivateParent n → PrivateParent n) :
    Dialogue (Fin n) (Piece (PrivateParent n) × Piece (PrivateParent n)) :=
  let a := actualTable fixed cuts
  let j := worst G a (o i) i
  let zero := (nullPiece none,nullPiece (other none))
  if a i (o i)<a i j then
    (localize M r i (o i) j x tab cuts template parents other []).bind (fun out => .ret (out.getD zero))
  else .ret zero

/-- All k rows receive a valid witness. A row with true shortfall zero uses
zero intervals in two named distinct parents, simplifying later maxima. -/
theorem spotRow_checked (v : Fin n → Valuation) (G : Fin n → Fin n → Prop) (M : Menu n m) (r i : Fin n)
    (x : Fin n → Fin m → ℝ) (tab : Fin n → Fin m → Invoice) (cuts : CutTable n) (p : Fin n → ℝ)
    (o : Equiv.Perm (Fin n)) (fixed : Fin n → Fin n → ℝ) (template : List (Cell n)) (parents : Fin n → List (Cell n))
    (other : PrivateParent n → PrivateParent n) (d : Fin n → ℝ) {cap rowUnit : ℝ} {N : ℕ} (N4 : 4 ≤ N)
    (cap0 : 0 ≤ cap) (different : ∀ s, s≠other s) (ledger : ∀ s, Sound v (charts template parents s))
    (spare : ∀ s, cap ≤ total r (charts template parents (other s))) (inv : ∀ j, RealInvoice v i r template (x i j) (tab i j))
    (cut : ∀ j, spec v r (flow p (j.val+1)) (parents j) (cuts j)) (raw : ∀ j, fixed i j=rowUnit-d j-listMass (x i) (M.debits i j))
    (own : G i (o i)) (unclip : x i (M.offset i (o i))=d (o i)) (clip : ∀ j, G i j → x i (M.offset i j) ≤ d j)
    (support : Supports G (fun i j => -M.cost tab i j) o p) (amounts : ∀ j, (tab i j).price ≤ cap)
    (flows : ∀ j : Fin n, flow p (j.val+1) ≤ cap) (count : ∀ j, (M.debits i j).length ≤ N) :
    Dialogue.Checked v (fun pair => Good v r i (charts template parents) pair.1 ∧ Good v r i (charts template parents) pair.2 ∧
      pair.1.parent≠pair.2.parent ∧ ref pair.1=ref pair.2 ∧ ∀ j, G i j →
      actualTable fixed cuts i j ≤ actualTable fixed cuts i (o i)+8*N*|val pair.1-val pair.2|)
      (4*N+14) (spotRow G M r i x tab cuts o fixed template parents other) := by
  classical
  let a := actualTable fixed cuts
  let j := worst G a (o i) i
  obtain ⟨ij,maximum⟩ := worst_spec G a (o i) i own
  change G i j at ij
  change ∀ h, G i h → a i h ≤ a i j at maximum
  have npos : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  rw [spotRow]
  by_cases high : a i (o i)<a i j
  · rw [if_pos high]
    have fee := localize_checked (N:=(N:ℝ)) v M r i (o i) j x tab cuts p template parents other [] d fixed cap0
      (by exact_mod_cast N4) (show 0<a i j-a i (o i) by linarith) different ledger spare inv cut raw unclip (clip j ij)
      (by simp [listMass,a]) (by simp [listMass]; linarith [support i j ij]) amounts flows (by simp) (by simp)
      (fun j => by exact_mod_cast count j)
    have size : 2*((leftList M r i (o i) j x tab cuts).length + ([]++rightList M r i (o i) j x tab cuts).length)+2 ≤ 4*N+14 := by
      simp only [leftList,rightList,charges,List.length_cons,List.length_map,List.nil_append]
      have := count (o i); have := count j; omega
    apply (fee.bind (n:=0) _ _).larger size
    rintro _ ⟨A,B,rfl,gA,gB,ne,eq,bound⟩; apply Dialogue.Checked.ret
    refine ⟨gA,gB,ne,eq,?_⟩
    intro h ih
    have loss := (div_le_iff₀ (show 0<8*(N:ℝ) by positivity)).mp bound
    change a i h ≤ a i (o i)+8*(N:ℝ)*|val A-val B|; linarith [maximum h ih]
  · rw [if_neg high]; apply Dialogue.Checked.ret
    have goodZero (p : PrivateParent n) : Good v r i (charts template parents) (nullPiece p) := by
      exact ⟨le_rfl,⟨(prefix_zero ..).symm,(prefix_zero ..).symm⟩,⟨(prefix_zero ..).symm,(prefix_zero ..).symm⟩⟩
    refine ⟨goodZero _,goodZero _,different _,rfl,?_⟩
    intro h ih; simp only [nullPiece,val,sub_self,abs_zero,mul_zero,add_zero]
    exact (maximum h ih).trans (le_of_not_gt high)

end
end Cake.NearCubic.Shortfalls
