import Cake.NearCubic.ExchangeCertificates
import Cake.NearCubic.ExchangeIndividual
import Cake.NearCubic.Forcing

/-! A common retirement threshold for one quarter of the sparse certificates
in the individual-exchange case (Lemma 8), and its affordable price support. -/
namespace Cake.NearCubic.Exchange
open Finset Certificates Matching
open scoped BigOperators
noncomputable section
open Classical

variable {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L]

/-- A certificate contains an edge whose forced matching loses at least `u`. -/
def Broken (G : L → L → Prop) (a : L → L → ℝ) (O : Equiv.Perm L) (u : ℝ)
    (c : Certificate G) : Prop :=
  ∃ M ∈ admissible c, ∃ j, LossAtLeast G a O u (M j) j

theorem holder_welfare (a : L → L → ℝ) (M : Equiv.Perm L) :
    holderWeight a M = welfare a M.symm := by
  have h := Equiv.sum_comp M (fun i => a i (M.symm i))
  simpa [holderWeight,welfare] using h

private theorem survivor_close (G : L → L → Prop) (a : L → L → ℝ)
    (O : Equiv.Perm L) (p : L → ℝ) (sup : Supports G a O p)
    {u : ℝ} {c : Certificate G} (good : ¬Broken G a O u c)
    {M : Equiv.Perm L} (hM : M ∈ admissible c) :
    welfare a O - (Fintype.card L : ℝ)*u ≤ holderWeight a M := by
  have hs : ∀ i, slack a O p i (M.symm i) ≤ u := by
    intro i
    by_contra! gt
    apply good
    refine ⟨M,hM,M.symm i,?_⟩
    rw [M.apply_symm_apply]
    intro T f eq
    exact gt.le.trans (slack_bounds_forcing G a O p sup _ _ T f eq)
  have h := sum_le_sum (s := (univ : Finset L)) (fun i _ => hs i)
  rw [sum_slack,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw [holder_welfare]
  linarith

/-- The perturbation lemma permits any table of whole-parent placement errors
obeying the per-entry bound. In particular the two errors may differ. -/
theorem half_certificates (G : L → L → Prop) (a : L → L → ℝ) (B₀ : Equiv.Perm L)
    (feas : Feasible G B₀) {t η B g u : ℝ} (ht : 0 ≤ t) (hη : 0 ≤ η) (hg : 0 < g)
    (near : NearFavorite G a B₀ t) (z : L → ℝ) (osc : ∃ r i, z r = 0 ∧ g ≤ |z i|)
    (bounded : ∀ i, |z i| ≤ B)
    (hu : u = g/(16*(Fintype.card L : ℝ)^2))
    (small : 20*(Fintype.card L : ℝ)*η ≤ g/(4*Fintype.card L))
    (err : L → L → Bool → L → L → ℝ)
    (errs : ∀ j l, j ≠ l → ∀ b i s, |err j l b i s| ≤ 5*η) :
    ∃ a' O', (a' = a ∨ ∃ j l, j ≠ l ∧ ∃ b, a' = individualTable a (err j l b) z j l b) ∧
      Optimal G a' O' ∧ NearFavorite G a' B₀ (t+2*B+10*η) ∧
      Fintype.card (Certificate G) ≤ 2*(univ.filter (Broken G a' O' u)).card := by
  classical
  let k : ℝ := Fintype.card L
  have hk : 0 < k := by dsimp [k]; exact_mod_cast Fintype.card_pos (α := L)
  have b0 : 0 ≤ B := (abs_nonneg _).trans (bounded (Classical.arbitrary L))
  obtain ⟨O,opt⟩ := optimal_exists G a feas
  obtain ⟨p,_,sup,_,_⟩ := supporting_matching G a O B₀ opt feas ht near
  let S := univ.filter fun c => ¬Broken G a O u c
  by_cases many : Fintype.card (Certificate G) ≤ 2*(univ.filter (Broken G a O u)).card
  · exact ⟨a,O,Or.inl rfl,opt,fun i j h => (near i j h).trans (by linarith),by omega⟩
  have sumCards : (univ.filter (Broken G a O u)).card + S.card = Fintype.card (Certificate G) := by
    simpa [S] using (card_filter_add_card_filter_not (s := (univ : Finset (Certificate G))) (Broken G a O u))
  have sn : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨c₀,hc₀⟩ := sn
  obtain ⟨j,l,ne,D,hD,E,hE,spread⟩ := individual_witness _ (admissible_preconnected c₀) z hg osc
  let tab := fun b => individualTable a (err j l b) z j l b
  have nearby (b) : NearFavorite G (tab b) B₀ (t+2*B+10*η) := by
    have nn := preserve_near_favorites G a (tab b) B₀ near
      (entry_perturbation a (err j l b) z j l ne b bounded (errs j l ne b))
    intro i j h; linarith [nn i j h]
  have ht' : 0 ≤ t+2*B+10*η := by linarith
  choose O' optimal using (fun b : Bool => optimal_exists G (tab b) feas)
  choose p' _ supports _ _ using
    (fun b : Bool => supporting_matching G (tab b) (O' b) B₀ (optimal b) feas ht' (nearby b))
  have closeD := survivor_close G a O p sup (mem_filter.mp hc₀).2 hD
  have closeE := survivor_close G a O p sup (mem_filter.mp hc₀).2 hE
  have identities (b : Bool) (M : Equiv.Perm L) :
      holderWeight (tab b) M = holderWeight a M + holderWeight (err j l b) M +
        (if b then (1:ℝ) else -1) * exchangeValue z j l M := orientation_identity _ _ _ _ _ _ _
  have boundErr (b : Bool) (M : Equiv.Perm L) :
      |holderWeight (err j l b) M| ≤ k*(5*η) := whole_error _ _ (errs j l ne b)
  have optBound (b : Bool) {c : Certificate G} {M : Equiv.Perm L} (hm : M ∈ admissible c) :
      holderWeight (tab b) M ≤ welfare (tab b) (O' b) := by
    rw [holder_welfare]; exact (optimal b).2 _ (admissible_open c hm)
  have largeHi := optBound true hD
  have largeLo := optBound false hE
  rw [identities] at largeHi largeLo
  simp only [reduceCtorEq, if_false, if_true, one_mul, neg_one_mul, ← sub_eq_add_neg] at largeHi largeLo
  have hku : k*u = g/k/16 := by rw [hu]; change k*(g/(16*k^2)) = _; field_simp <;> ring
  have four : g/(4*k) = g/k/4 := by ring
  have geom : g/(4*k) ≤ (g/k-2*(k*u)-4*(k*(5*η)))/2 := by
    change 20*k*η ≤ g/(4*k) at small
    rw [four] at small ⊢
    rw [hku]
    linarith [div_pos hg hk]
  have fee : u ≤ (g/(4*k))/k := by rw [hu]; change g/(16*k^2) ≤ (g/(4*k))/k; field_simp; nlinarith
  let ok := fun (c : Certificate G) b => Broken G (tab b) (O' b) u c
  have row (c : Certificate G) (_hc : c ∈ (univ : Finset (Certificate G))) : Fintype.card Bool ≤ 2*(univ.filter (ok c)).card := by
    let J := c.val.1.symm
    have hJ : J ∈ admissible c := distinguished_mem c
    have baseUp : holderWeight a J ≤ welfare a O := by rw [holder_welfare]; exact opt.2 _ (admissible_open c hJ)
    have losses := signed_loss (valJ := exchangeValue z j l J) closeD closeE baseUp spread largeHi largeLo
      (boundErr true D) (boundErr false E) (boundErr true J) (boundErr false J)
    have expose (b : Bool) (h : g/(4*k) ≤ welfare (tab b) (O' b)-holderWeight (tab b) J) : ok c b := by
      rw [holder_welfare] at h
      obtain ⟨i,hi⟩ := loss_exposes_edge G (tab b) (O' b) J.symm (p' b) (supports b) h
      refine ⟨J,hJ,J.symm i,?_⟩
      rw [J.apply_symm_apply]
      exact fun T f eq => fee.trans (hi T f eq)
    have existsGood : ∃ b, ok c b := by
      rcases losses with h|h
      · apply Exists.intro true; apply expose
        simpa only [identities,if_true,one_mul] using geom.trans h
      · apply Exists.intro false; apply expose
        simpa [identities,← sub_eq_add_neg] using geom.trans h
    obtain ⟨b,hb⟩ := existsGood
    have hn := card_pos.mpr (⟨b, mem_filter.mpr ⟨mem_univ _,hb⟩⟩ :
      (univ.filter (ok c)).Nonempty)
    simp only [Fintype.card_bool]; omega
  obtain ⟨b,hb⟩ := averageOn univ ok 2 row
  exact ⟨tab b,O' b,Or.inr ⟨j,l,ne,b,rfl⟩,optimal b,nearby b,by
    change Fintype.card (Certificate G) ≤ 2*(univ.filter fun c => ok c b).card; simpa using hb⟩

/-- Converts a common forcing threshold to a single affordable credit schedule
that has certified slack on an edge of each counted certificate. -/
theorem affordable_credits (G : L → L → Prop) (a : L → L → ℝ) (O B₀ : Equiv.Perm L)
    (opt : Optimal G a O) (feas : Feasible G B₀) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u)
    (near : NearFavorite G a B₀ t) (budget : (Fintype.card L : ℝ)^3 * (t+u) ≤ 1/4) :
    ∃ p : L → ℝ, (∀ j, 0 ≤ p j) ∧ Supports G a O p ∧ (∑ j, p j) ≤ 1/4 ∧
      ∀ c : Certificate G, Broken G a O u c → ∃ M ∈ admissible c, ∃ j,
        u/(Fintype.card L : ℝ) ≤ slack a O p (M j) j := by
  obtain ⟨p,nn,support,cap,expose⟩ := simultaneous_credits G a O B₀ opt feas ht hu near
  have one : (1 : ℝ) ≤ Fintype.card L := by exact_mod_cast Fintype.card_pos (α := L)
  have le : u/(Fintype.card L : ℝ) ≤ u := div_le_self hu.le one
  have bill : (Fintype.card L : ℝ)^3 * (t + u/(Fintype.card L : ℝ)) ≤
      (Fintype.card L : ℝ)^3 * (t + u) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨p,nn,support,cap.trans (bill.trans budget),?_⟩
  rintro c ⟨M,hm,j,forced⟩
  exact ⟨M,hm,j,expose _ _ (by simpa using admissible_open c hm (M j)) forced⟩

end
end Cake.NearCubic.Exchange
