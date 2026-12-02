import Cake.NearCubic.FeasibleGroups

/-! The completed restart protocol returns physical charts on the original
bank. The cost is amortized against the number of groups actually returned. -/
namespace Cake.NearCubic.Rounding
noncomputable section
open Classical Finset Physical
open scoped BigOperators
variable {n d c : ℕ} [NeZero n] [NeZero d] [NeZero c]

/-- Actual output of the outer loop, with the frozen request and its physical
rounding on the same run. The request is tested only on certified histories. -/
theorem division_with_request (D : Fin d → Cell n) (v : Fin n → Valuation) (want : Request n c)
    (owner : Fin c) (b : ℕ) (initial : Signature n) (bpos : 1 ≤ b)
    (cells : 2*(2*n*c+1) ≤ 2^b) (buyers : n ≤ 2^b)
    (sound : ∀ a, Sound v [D a]) (disjoint : DisjointInteriors D) (cap : ∀ a i, (D a).mass i ≤ 1)
    (feasible : ∀ l sig logs, TestHistory v (gapSize b l) initial sig logs → ValidLogs D logs →
      ∀ read : Fin (testCoordinates logs).length → Fin n → ℝ,
      (∀ a, Sound v [expanded D (testCoordinates logs) read a]) →
      ∃ p : Plan (addressCount D (testCoordinates logs)) c,
        want l sig logs (grantTable (expanded D (testCoordinates logs) read) p))
    {out q} (done : Dialogue.Completes v (divisions (groupBuilder D want) owner b (b+1) 0 initial []) out q) :
    ∃ z, out=some z ∧ TestHistory v (gapSize b z.phaseNo) initial z.frozen z.tests ∧
      want z.phaseNo z.frozen z.tests z.proposed.value ∧
      (∀ j, Sound v (z.pieces j)) ∧
      (∀ i j, |total i (z.pieces j) - z.proposed.value i j| ≤ accuracy b z.phaseNo) ∧
      (∀ x, (∑ j, (atPoint x).cells (z.pieces j)) = ∑ a, (atPoint x).cells [D a]) ∧
      q+phasePrice n c b (2*n*n)*(classes initial).card ≤
        2*phasePrice n c b (2*n*n)*(classes z.frozen).card := by
  let M := 2*(2*n*c+1)
  let usable := fun (_ : ℕ) (_ : Signature n) logs => ValidLogs D logs
  have build := fun l sig log => groupBuilder_properties v D want l sig log sound disjoint cap
  have adv : ∀ l sig logs state e adds q₀ q₁, l≤b →
      TestHistory v (gapSize b l) initial sig logs → usable l sig logs →
      Dialogue.Completes v (groupBuilder D want l sig logs) state q₀ →
      Dialogue.Completes v (attempt state sig (classes sig).card b l owner) (.restart e adds) q₁ →
      usable (l+1) e (logs++adds) := by
    intro l sig logs state e adds q₀ q₁ lb past prev got ran
    obtain ⟨⟨ledger,_,_,single,sheet,_⟩,_⟩ := got.checked (build _ _ _)
    have fresh := (ran.checked (attempt_locality_exact v state sig _ _ _ owner ledger single)).1
    intro z mem
    rcases List.mem_append.mp mem with h|h
    · exact prev z h
    · obtain ⟨len,inc⟩ := fresh z h
      exact ⟨len,fun x => (inc x).trans_eq (sheet x)⟩
  have make : ∀ l sig logs, usable l sig logs → l≤b → TestHistory v (gapSize b l) initial sig logs →
      Dialogue.Checked v (fun s => Prepared v s (classes sig).card M) (2*n*n) (groupBuilder D want l sig logs) := by
    intro l sig logs valid lb past
    have len := past.count
    have cls := classes_le sig
    have bound : logs.length ≤ n := by omega
    apply ((build l sig logs).larger (Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 bound))).post
    rintro s ⟨ledger,small,cap,_,_,_⟩
    have step := Nat.mul_le_mul_right c (Nat.mul_le_mul_left 2 cls)
    exact ⟨ledger, by dsimp [M]; nlinarith, Nat.mul_le_mul_left 2 (Nat.add_le_add_right step 1), cap⟩
  have growth : 2^0 ≤ (classes initial).card := by
    apply Finset.card_pos.mpr; exact ⟨initial 0,mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨z,e,valid,past,⟨_,got⟩,⟨_,ran⟩,ledger,acc,bill⟩ :=
    divisions_complete_with v _ owner b M _ initial bpos cells buyers usable adv make (b+1) 0 initial []
      (by simp) growth (by intro t h; simp at h) (.empty _) done
  obtain ⟨⟨ok,_,_,single,sheet,requested⟩,_⟩ := got.checked (build _ _ _)
  have finalSheet := (ran.checked (attempt_locality_exact v z.proposed z.frozen _ _ _ owner ok single)).1
  exact ⟨z,e,past,requested (feasible _ _ _ past valid),ledger,acc,fun x => (finalSheet x).trans (sheet x),bill⟩

end
end Cake.NearCubic.Rounding
