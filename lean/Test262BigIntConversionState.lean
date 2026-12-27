import Test262BigIntConversionCast

/-! Number-hint ToPrimitive on closed ordinary literal objects.
Object.prototype.valueOf returns the receiver, so it is followed by
the explicit toString only when the literal has no own valueOf.
Closed user hooks either produce a primitive or throw Test262Error.
The call projection retains method order and any earlier mutations. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.BigIntConversion
open Values

inductive Hook where
  | plain (d : Datum)
  | count (d : Datum)
  | once (d : Datum)
  | fail
  deriving Repr, Lean.ToExpr

structure Methods where
  exotic : Option Hook := none
  valueOf : Option Hook := none
  toString : Option Hook := none
  deriving Repr, Lean.ToExpr

inductive Arg where
  | datum (d : Datum)
  | stringRef
  | symbol
  | object (h : Methods)
  deriving Repr, Lean.ToExpr

structure State where
  text : Text := []
  first : Bool := true
  calls : Nat := 0

inductive Method where
  | exotic
  | valueOf
  | inherited
  | toString
  deriving Repr, DecidableEq

inductive Selected : Methods → List Method → Hook → Prop where
  | exotic : Selected ⟨some action,v,t⟩ [.exotic] action
  | valueOf : Selected ⟨none,some action,t⟩ [.valueOf] action
  | fallback : Selected ⟨none,none,some action⟩ [.inherited,.toString] action

def select : Methods → Option (List Method × Hook)
  | ⟨some h,_,_⟩ => some ([.exotic],h)
  | ⟨none,some h,_⟩ => some ([.valueOf],h)
  | ⟨none,none,some h⟩ => some ([.inherited,.toString],h)
  | _ => none

theorem selected_iff : select m = some (log,h) ↔ Selected m log h := by
  constructor
  · intro ok
    unfold select at ok
    split at ok
    · cases ok; exact .exotic
    · cases ok; exact .valueOf
    · cases ok; exact .fallback
    · cases ok
  · intro spec; cases spec <;> rfl

abbrev Return := Option Objects.Value

def Hook.apply (s : State) : Hook → Option (Return × State)
  | .plain d => some (some (.primitive d),s)
  | .count d =>
    if s.calls < 2^53 then some (some (.primitive d),{s with calls := s.calls + 1}) else none
  | .once d =>
    if s.first then some (some (.primitive d),{s with first := false}) else some (none,s)
  | .fail => some (none,s)

inductive Action (s : State) : Hook → Return → State → Prop where
  | plain : Action s (.plain d) (some (.primitive d)) s
  | count : s.calls < 2^53 →
      Action s (.count d) (some (.primitive d)) {s with calls := s.calls + 1}
  | first : s.first = true →
      Action s (.once d) (some (.primitive d)) {s with first := false}
  | later : s.first = false → Action s (.once d) none s
  | fail : Action s .fail none s

theorem action_iff : Hook.apply s h = some (v,t) ↔ Action s h v t := by
  constructor
  · intro ok
    cases h with
    | plain => cases ok; exact .plain
    | count =>
      rw [Hook.apply] at ok
      split at ok
      next bound => cases ok; exact .count bound
      next => cases ok
    | once =>
      rw [Hook.apply] at ok
      cases b : s.first with
      | false => rw [b] at ok; cases ok; exact .later b
      | true => rw [b] at ok; cases ok; exact .first b
    | fail => cases ok; exact .fail
  · intro spec
    cases spec with
    | count bound => rw [Hook.apply,ite_eq_left bound]
    | first yes => rw [Hook.apply,yes];rfl
    | later no => rw [Hook.apply,no];rfl
    | _ => rfl

def prepare (s : State) : Arg → Option (List Method × Return × State)
  | .datum x => some ([],some (.primitive x),s)
  | .stringRef => some ([],some (.primitive (.text s.text)),s)
  | .symbol => some ([],some (.symbol 0),s)
  | .object m => do
    let (log,h) ← select m
    let (v,t) ← h.apply s
    return (log,v,t)

inductive Prepared (s : State) : Arg → List Method → Return → State → Prop where
  | datum : Prepared s (.datum x) [] (some (.primitive x)) s
  | stringRef : Prepared s .stringRef [] (some (.primitive (.text s.text))) s
  | symbol : Prepared s .symbol [] (some (.symbol 0)) s
  | object : Selected m log h → Action s h v t → Prepared s (.object m) log v t

theorem prepared_iff : prepare s a = some (log,v,t) ↔ Prepared s a log v t := by
  constructor
  · intro ok
    cases a with
    | datum => cases ok; exact .datum
    | stringRef => cases ok; exact .stringRef
    | symbol => cases ok; exact .symbol
    | object m =>
      rw [prepare] at ok
      obtain ⟨⟨_,_⟩,chosen,ok⟩ := Objects.Assign.bind_some_iff.mp ok
      obtain ⟨⟨_,_⟩,run,ok⟩ := Objects.Assign.bind_some_iff.mp ok
      cases ok; exact .object (selected_iff.mp chosen) (action_iff.mp run)
  · intro spec
    cases spec with
    | object chosen run =>
      rw [prepare,selected_iff.mpr chosen]
      dsimp only [Bind.bind,Option.bind]
      rw [action_iff.mpr run]; rfl
    | _ => rfl

def evaluate (s : State) (a : Arg) : Option (List Method × Result × State) := do
  let (log,x,t) ← prepare s a
  match x with
  | none => return (log,.testError,t)
  | some v => return (log,← invoke v,t)

inductive Evaluation (s : State) (a : Arg) (log : List Method) : Result → State → Prop where
  | success : Prepared s a log (some v) t → Called v r → Evaluation s a log r t
  | abrupt : Prepared s a log none t → Evaluation s a log .testError t

theorem evaluation_iff : evaluate s a = some (log,r,t) ↔ Evaluation s a log r t := by
  constructor
  · intro ok
    obtain ⟨⟨_,v,_⟩,ready,ok⟩ := Objects.Assign.bind_some_iff.mp ok
    cases v with
    | none => cases ok; exact .abrupt (prepared_iff.mp ready)
    | some =>
      obtain ⟨_,out,ok⟩ := Objects.Assign.bind_some_iff.mp ok
      cases ok; exact .success (prepared_iff.mp ready) (called_iff.mp out)
  · intro spec
    cases spec with
    | abrupt ready => rw [evaluate,prepared_iff.mpr ready]; rfl
    | success ready call =>
      rw [evaluate,prepared_iff.mpr ready]
      dsimp only [Bind.bind,Option.bind]
      rw [called_iff.mpr call]; rfl

theorem unique (left : Evaluation s a log r t) (right : Evaluation s a log' r' t') :
    log = log' ∧ r = r' ∧ t = t' := by
  have eq := Option.some.inj ((evaluation_iff.mpr left).symm.trans (evaluation_iff.mpr right))
  cases eq
  exact ⟨rfl,rfl,rfl⟩

theorem once (x : Datum) (s : State) (start : s.first = true) :
    let obj := Arg.object {exotic := some (.once x)}
    let t := {s with first := false}
    Prepared s obj [.exotic] (some (.primitive x)) t ∧
    Evaluation t obj [.exotic] .testError t :=
  ⟨.object .exotic (.first start),.abrupt (.object .exotic (.later rfl))⟩

end JsProof.Test262.BigIntConversion
