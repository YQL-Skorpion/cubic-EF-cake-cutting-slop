import Cake.SingleLog.BalancedProposalMenu
import Cake.SingleLog.PhysicalExecution
import Cake.SingleLog.Attempts

/-! A complete expensive attempt on the original bank: rebuild, mint, prepare
the menu, physically pay its invoices, and return the certified placement.
Both kinds of overflow retain the actual tests on the original bank. -/
namespace Cake.SingleLog.Balanced
open NearCubic NearCubic.Physical NearCubic.Rounding Finset Classical
open Cake.SingleLog.PhysicalSplit Cake.SingleLog.Mint Cake.SingleLog.Rounding
noncomputable section
variable {n a k t : ℕ} [NeZero n]

structure PaidPlacement (fixed : Fin k → Stock n) (label : Fin n ↪ Fin k)
    (G : Fin n → Fin n → Prop) (home : Fin n → Fin t) (η scale r τ : ℝ) where
  pieces : Kind k t n → Stock n
  menu : Menu pieces η scale r
  grants : Fin n → Stock n
  placed : Placement (assembleStocks pieces fixed label grants) G home
    menu.first menu.second menu.threshold τ (scale^15)

def runExpensive [NeZero a] (B : FamilyBudget n a k t) (D : Fin a → Cell n)
    (C : Finset (Fin n)) (sig : Signature n) (log : List (PhysicalTest n))
    (fixed : Fin k → Stock n) (label : Fin n ↪ Fin k) (G : Fin n → Fin n → Prop)
    (home : Fin n → Fin t) (w P deg : ℕ) (β τ : ℝ) :
    Dialogue (Fin n) (Attempts.Outcome n (PaidPlacement fixed label G home
      (coarseAccuracy P deg β) (stageScale P deg) B.auxiliary τ)) :=
  let η := coarseAccuracy P deg β
  let scale := stageScale P deg
  let g := scale*η/(2*(n:ℝ))
  let u := (C.image sig).card/2
  (rebuildAndPropose B D C log g u sig w P deg β).bind fun result =>
    match result.2 with
    | none => .ret (.overflow sig [])
    | some (_, .overflow e tests) => .ret (.overflow e tests)
    | some (_, .allocated pieces e tests) =>
      let charts j := pieces (code j)
      (finishMint charts fixed label G home e w P deg β B.auxiliary τ).bind fun
        | .invalid => .ret (.overflow sig [])
        | .overflow f more => .ret (.overflow f (tests ++ more))
        | .placed M grants f more out => .ret (.done ⟨charts,M,grants,out⟩ f (tests ++ more))

/-- The returned placement is paired with its geometric and numerical facts
on the original, pre-restart bank. The child split and its bill refer to the
same chosen menu and its physical pieces. -/
structure PaidFacts (v : Fin n → Valuation) (B : FamilyBudget n a k t) (D : Fin a → Cell n)
    (C : Finset (Fin n)) (sig : Signature n)
    {fixed : Fin k → Stock n} {label : Fin n ↪ Fin k}
    {G : Fin n → Fin n → Prop} {home : Fin n → Fin t} {η scale τ : ℝ}
    (p : PaidPlacement fixed label G home η scale B.auxiliary τ) : Prop where
  cover : ∀ x, (∑ j,(atPoint x).cells (p.pieces j)) = ∑ z,(atPoint x).cells [D z]
  sound : ∀ j, Sound v (p.pieces j)
  bases : ∀ i j, |total i (p.pieces (baseColor j)) -
    ((∑ z, B.base z j*(D z).mass i) + spare t n B.remaining B.bank B.auxiliary B.scale/k)| ≤ η
  banks : ∀ i j, |total i (p.pieces (groupColor j))-B.bank| ≤ η
  grant_cover : ∀ x, (∑ j,(atPoint x).cells (p.grants j)) = (atPoint x).cells (p.pieces auxColor)
  grant_sound : ∀ j, Sound v (p.grants j)
  final_sound : ∀ j, Sound v (finalStock p.menu.first p.menu.second p.menu.threshold
    (fun j => fixed (label j) ++ p.pieces (baseColor (label j)))
    (fun j => p.pieces (xColor j)) (fun j => p.pieces (yColor j)) p.grants
    p.placed.baseMatch p.placed.extraMatch j)
  bill :
    let H := (C.filter (chooseFirst p.menu.first p.menu.second p.menu.threshold)).card
    let T := (C.filter (fun i => ¬chooseFirst p.menu.first p.menu.second p.menu.threshold i)).card
    H+T = C.card ∧ 0 < H ∧ 0 < T ∧ k^2*(classes sig).card ≤ 256*((H+T)^3-(H^3+T^3))

private def MenuCharge {pieces : Kind k t n → Stock n} {η scale r : ℝ}
    (C : Finset (Fin n)) (size width : ℕ) (m : Menu pieces η scale r) : Prop :=
  let H := (C.filter (chooseFirst m.first m.second m.threshold)).card
  let T := (C.filter (fun i => ¬chooseFirst m.first m.second m.threshold i)).card
  H+T=C.card ∧ 0<H ∧ 0<T ∧ size^2*width ≤ 256*((H+T)^3-(H^3+T^3))

omit [NeZero n] in
private theorem valid_append {d : ℕ} {D : Fin d → Cell n} {l m : List (PhysicalTest n)}
    (hl : ValidLogs D l) (hm : ValidLogs D m) : ValidLogs D (l++m) := by
  intro z hz
  rcases List.mem_append.mp hz with h|h
  · exact hl z h
  · exact hm z h

/-- The branch on invalid menus or valuations is unreachable. Source
hypotheses for the comparisons are exactly the old fractional comparisons
before either round; no physical placement or cost-drop premise is needed. -/
theorem runExpensive_checked [NeZero a] (B : FamilyBudget n a k t) (D : Fin a → Cell n)
    (C : Finset (Fin n)) (initial sig : Signature n) (log : List (PhysicalTest n))
    (fixed : Fin k → Stock n) (label : Fin n ↪ Fin k) (G : Fin n → Fin n → Prop)
    (home : Fin n → Fin t) (w P deg : ℕ) (β τ : ℝ) (v : Fin n → Valuation)
    (degree : 8 ≤ deg) (large : 150*deg ≤ P) (buyers : n ≤ k) (ample : 100*k ≤ P)
    (colors : k+t+1+2*n ≤ P) (budget : w ≤ P) (beta : stageScale P deg^30 ≤ β)
    (bankEq : B.bank = β/(P:ℝ)^3) (scaleEq : B.scale = stageScale P deg)
    (bankUnit : β/(P:ℝ)^3 ≤ 1) (rpos : 0 < B.auxiliary)
    (fits : 2*stageScale P deg ≤ B.auxiliary) (bill : (n:ℝ)*(2*stageScale P deg) ≤ B.auxiliary)
    (τbig : stageScale P deg ≤ τ)
    (sound : ∀ z, Sound v [D z]) (normalized : ∀ i, (∑ z, (D z).mass i) = 1)
    (distinct : ∀ x, (∑ z, (atPoint x).cells [D z]) ≤ 1) (valid : ValidLogs D log)
    (group : ∀ i∈C, ∀ j∈C, initial i = initial j) (overfull : 8*(k-C.card+1) < (classes sig).card)
    (sf : ∀ j, Sound v (fixed j)) (openId : ∀ i, G i i)
    (fav : ∀ i j, G i j → home i = home j →
      total i (fixed (label j)) + (∑ z, B.base z (label j)*(D z).mass i) ≤
      total i (fixed (label i)) + ∑ z, B.base z (label i)*(D z).mass i)
    (margin : ∀ i j, G i j → home i ≠ home j →
      total i (fixed (label j)) + (∑ z, B.base z (label j)*(D z).mass i) + 20*(β/(P:ℝ)^3) ≤
      total i (fixed (label i)) + ∑ z, B.base z (label i)*(D z).mass i) :
    let w0 := (C.image sig).card/2
    let η := coarseAccuracy P deg β
    let g := stageScale P deg*η/(2*(n:ℝ))
    TestHistory v g initial sig log →
    Dialogue.Checked v (fun
      | .overflow e tests => TestHistory v g sig e tests ∧ w < (classes e).card ∧ ValidLogs D tests
      | .done res e tests => TestHistory v g sig e tests ∧ ValidLogs D tests ∧ PaidFacts v B D C sig res)
      ((2*log.length*n + roundNumber P deg * roundCost n (Fintype.card (Kind k t n)) w (2*w0)) +
        roundNumber P deg * roundCost n n w 0)
      (runExpensive B D C sig log fixed label G home w P deg β τ) := by
  intro count η g hist
  have posP : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have sp : 0 < stageScale P deg := by unfold stageScale; positivity
  have bp : 0 < β := (pow_pos sp 30).trans_le beta
  have γpos : 0 < β/(P:ℝ)^3 := by positivity
  have np : n ≤ P := by omega
  have main := rebuildAndPropose_checked B D v w P deg β degree large np colors budget beta sound
    normalized distinct valid group overfull buyers hist
  unfold runExpensive
  apply main.bind
  rintro ⟨read,opt⟩ ⟨soundE,cover,values,result⟩
  let marks := testCoordinates log
  let E := expanded D marks read
  let B' := B.rebuild D marks
  have norm (i : Fin n) : (∑ z, (E z).mass i) = 1 := by
    simpa only [mul_one, normalized i] using values i (fun _ => 1)
  have onBase (i j : Fin n) :
      (∑ z, B'.base z (label j)*(E z).mass i) = ∑ z, B.base z (label j)*(D z).mass i := by
    simpa only [B',FamilyBudget.rebuild,mul_comm] using values i (fun z => B.base z (label j))
  have transLog {tests} (s : ValidLogs E tests) : ValidLogs D tests :=
    transport_restricted_tests s (fun x => (cover x).le)
  cases opt with
  | none => exact result.elim
  | some tuple =>
    rcases tuple with ⟨A,res⟩
    change prepareFromReadings C log g count = some A ∧ _ at result
    obtain ⟨_,pass⟩ := result
    cases res with
    | overflow e tests =>
      obtain ⟨h,overflow,localTests⟩ := pass
      exact .ret ⟨h,overflow,transLog localTests⟩
    | allocated pieces e tests =>
      obtain ⟨firstHistory,localTests,success⟩ := pass
      let charts (j : Kind k t n) := pieces (code j)
      let Q := A.2.physicalRate E
      have mint := success.minted
      change Minted v E charts B'.base Q A.1.designated B.remaining B.bank B.auxiliary
        B.scale A.2.threshold η (fineAccuracy P deg β) at mint
      rw [bankEq,scaleEq] at mint
      have qbound (i : Fin n) : |∑ z, (E z).mass i * Q z| ≤ 1 := by
        have nn (z) : 0 ≤ (E z).mass i := by
          rw [soundE z (E z) (List.mem_singleton_self _) i]; exact (v i).mass_nonneg _ _
        calc
          _ ≤ ∑ z, |(E z).mass i * Q z| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ z, (E z).mass i := by
            apply sum_le_sum; intro z _
            rw [abs_mul,abs_of_nonneg (nn z)]
            exact mul_le_of_le_one_right (nn z) (A.2.physicalRate_bound E z)
          _ = 1 := norm i
      have next := finishMint_checked v E charts fixed label G home e B'.base Q A.1.designated
        w P deg β B.remaining B.auxiliary A.2.threshold τ (fineAccuracy P deg β)
        degree large np budget beta γpos bankUnit (by exact_mod_cast ample) buyers rpos fits bill τbig
        soundE norm sf qbound A.2.threshold_bound openId mint
        (fun i j openEdge same => by simpa only [onBase] using fav i j openEdge same)
        (fun i j openEdge diff => by simpa only [onBase] using margin i j openEdge diff)
      apply Dialogue.Checked.bind (n:=0) next
      intro out after
      cases out with
      | invalid => exact after.elim
      | overflow f more =>
        obtain ⟨secondHistory,overflow,moreValid⟩ := after
        exact .ret ⟨firstHistory.append secondHistory,overflow,
          valid_append (transLog localTests) (transLog moreValid)⟩
      | placed M grants f more physical =>
        obtain ⟨payment,finalSound⟩ := after
        obtain ⟨secondHistory,moreValid,grantCover,grantSound,_⟩ := payment
        have charge := FamilySuccess.menu_charge (B:=B') large degree buyers (by omega) bp scaleEq
          sig (show count = (C.image sig).card/2 from rfl) overfull charts A success
        have allMenus : ∀ m : Menu charts η B.scale B.auxiliary,
            MenuCharge C k (classes sig).card m := fun m => by
          obtain ⟨h,l,r,_,_,b⟩ := charge m
          exact ⟨h,l,r,b⟩
        rw [scaleEq] at allMenus
        obtain ⟨sum,hi,lo,drop⟩ := allMenus M
        apply Dialogue.Checked.ret
        refine ⟨firstHistory.append secondHistory,valid_append (transLog localTests) (transLog moreValid),
          fun x => (success.minted.cover x).trans (cover x),success.minted.sound,?_,success.minted.groupBank,
          grantCover,grantSound,finalSound,sum,hi,lo,drop⟩
        intro i j
        have measured := values i (fun z => B.base z j)
        change (∑ z, (E z).mass i * B'.base z j) = _ at measured
        have fromMint := success.minted.baseGrant i j
        change |total i (charts (baseColor j)) - ((∑ z, B'.base z j*(E z).mass i) + _)| ≤ η at fromMint
        have swap : (∑ z, B'.base z j*(E z).mass i) = ∑ z, B.base z j*(D z).mass i := by
          simpa only [mul_comm] using measured
        exact swap ▸ fromMint

end
end Cake.SingleLog.Balanced
