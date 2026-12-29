import Test262DateISOInputs
import ObjectStringEntries
import Test262Assert

set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateISO
open Objects Objects.Dates
open Values (Text Number)
open DateISORealm (realm)

inductive Expect where
  | text (s : Text)
  | endChar (s : Text)
  | error (range : Bool)
  deriving Lean.ToExpr

structure Program where
  input : Source
  expected : Expect
  deriving Lean.ToExpr

def finalUnit (s want : Text) :=
  let base := StringIndex.base none s
  decide (StringIndex.own s base Assign.lengthKey =
    some (.data (.primitive (.number (.ofNat s.length))) false false false)) &&
  decide (ObjectBox.numeric false (.ofNat s.length) (.ofInt (-1)) =
    some (.ofNat (s.length-1))) &&
  decide (StringIndex.own s base (Assign.indexKey (s.length-1)) =
    some (.data (.primitive (.text want)) false true false))

structure Indexed (s want : Text) : Prop where
  length : StringIndex.own s (StringIndex.base none s) Assign.lengthKey =
    some (.data (.primitive (.number (.ofNat s.length))) false false false)
  index : DateRounding.Addition (.ofNat s.length) (.ofInt (-1)) (.ofNat (s.length-1))
  unit : StringIndex.own s (StringIndex.base none s) (Assign.indexKey (s.length-1)) =
    some (.data (.primitive (.text want)) false true false)

theorem indexed {s want} (ok : finalUnit s want = true) : Indexed s want := by
  unfold finalUnit at ok
  dsimp only at ok
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq] at ok
  exact ⟨ok.1.1,DateRounding.addition ok.1.2,ok.2⟩

def matchesResult : Expect → ISO.Result → Bool
  | .text want,.normal s => decide (s = want)
  | .endChar want,.normal s => finalUnit s want
  | .error b,.rangeError => b
  | _,_ => false

inductive Observed (w : World Unit) : Expect → ISO.Result → Prop where
  | text : Harness.same (.text s) (.text want) = true → Observed w (.text want) (.normal s)
  | unit : Indexed s want → Observed w (.endChar want) (.normal s)
  | range : DateRealm.Caught DateISORealm.range w t → w.extendsHeap t →
      Observed w (.error true) .rangeError

theorem observed {w : World Unit} {e r} (ready : DateISORealm.Ready w)
    (ok : matchesResult e r = true) : Observed w e r := by
  cases e with
  | text want =>
    cases r with
    | normal s =>
      have eq : s = want := of_decide_eq_true ok
      exact .text ((Harness.same_iff _ _).mpr (congrArg Values.Datum.text eq))
    | _ => cases ok
  | endChar =>
    cases r with
    | normal => exact .unit (indexed ok)
    | _ => cases ok
  | error b =>
    cases r with
    | rangeError =>
      change b = true at ok
      cases ok
      obtain ⟨_,caught,kept⟩ := DateRealm.caught ready.exception
      exact .range caught kept
    | _ => cases ok

def check (p : Program) :=
  (eval p.input).any fun e => (ISO.render e).any (matchesResult p.expected)

def Verified (p : Program) :=
  ∃ e i w out, Computed p.input e ∧ DateRealm.Created realm initial e i w ∧
    DateISORealm.Resolves w i ∧ ISO.Steps w (.object i) out ∧ Observed w p.expected out

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases src : eval p.input with
  | none => rw [src] at ok; cases ok
  | some e =>
    rw [src] at ok
    change (ISO.render e).any (matchesResult p.expected) = true at ok
    cases value : ISO.render e with
    | none => rw [value] at ok; cases ok
    | some out =>
      rw [value] at ok
      obtain ⟨computed,valid⟩ := computed src
      have start := DateISORealm.ready () []
      obtain ⟨_,_,created⟩ := DateRealm.create start.base valid
      have ready := start.keep created.extendsOld
      exact ⟨_,_,_,_,computed,created,ready.bound created.holds,
        ISO.sound ((ISO.present created.holds.slot).trans value),observed ready ok⟩

end JsProof.Test262.DateISO
