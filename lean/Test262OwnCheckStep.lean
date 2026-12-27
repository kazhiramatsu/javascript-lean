import Test262OwnCheckCall

/-!
The assertion machine. SameValue compares canonical primitive representations,
including the two zeros. A fresh Test262Error is the only explicit user throw.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.OwnCheck
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def plain (s : State) : Term → Option V
  | .methodType target api => do
    method s (← target.eval s) api
    return str "function"
  | .property api k => do
    guard (visible api.id k)
    let obj ← s.node api.id
    match obj.own k with
    | none => return .undef
    | some (.data v ..) => return v
    | _ => none
  | .ref x => lookup s x
  | .field x k => do
    let obj ← ordinary s (← lookupId s x)
    let some (.data v ..) := obj.own k | none
    return v
  | .question .. => none

def negated (b : Bool) (count : Nat) : V :=
  flag (if count % 2 == 1 then !b else b)

def Term.eval (s : State) : Term → Option (V × State)
  | .question q n => do
    let (.normal (.primitive (.flag b)),t) ← q.run s | none
    return (negated b n,t)
  | a => do return (← plain s a,s)

def Term.Evaluates (s : State) : Term → V → State → Prop
  | .question q n,v,t => ∃ b, q.Checked s (.normal (flag b),t) ∧ v = negated b n
  | a,v,t => plain s a = some v ∧ t = s

theorem plain_iff {a s v t} :
    (do return (← plain s a,s) : Option (V × State)) = some (v,t) ↔
      plain s a = some v ∧ t = s := by
  constructor
  · intro ok
    obtain ⟨w,found,done⟩ := unpack ok
    cases done
    exact ⟨found,rfl⟩
  · rintro ⟨found,rfl⟩; rw [found]; rfl

theorem Term.eval_iff {a : Term} {s t v} : a.eval s = some (v,t) ↔ a.Evaluates s v t := by
  cases a with
  | question q n =>
    constructor
    · intro ok
      obtain ⟨⟨result,after⟩,step,rest⟩ := unpack ok
      cases result with
      | normal value =>
        cases value with
        | primitive z =>
          cases z <;> cases rest
          exact ⟨_,Query.run_iff.mp step,rfl⟩
        | _ => cases rest
      | _ => cases rest
    · rintro ⟨b,h,rfl⟩
      rw [eval,Query.run_iff.mpr h];rfl
  | _ => exact plain_iff

def assertValue (s : State) (a : Term) (expected : V) (e : Event) : Option State := do
  let (v,t) ← a.eval s
  guard (decide (v = expected))
  return emit t e

def Asserts (s : State) (a : Term) (expected : V) (e : Event) (u : State) : Prop :=
  ∃ t, a.Evaluates s expected t ∧ u = emit t e

theorem assertValue_iff {s a v e u} : assertValue s a v e = some u ↔ Asserts s a v e u := by
  constructor
  · intro ok
    obtain ⟨⟨w,t⟩,found,rest⟩ := unpack ok
    obtain ⟨_,test,done⟩ := unpack rest
    have eq : w = v := of_decide_eq_true (guarded test)
    subst w
    exact ⟨t,Term.eval_iff.mp found,(Option.some.inj done).symm⟩
  · rintro ⟨t,h,rfl⟩
    rw [assertValue,Term.eval_iff.mpr h]
    dsimp only [bind,Option.bind]
    rw [decide_eq_true (Eq.refl v)]
    rfl

def catches (s : State) (harness : Bool) (q : Query) : Option State := do
  let (c,t) ← q.run s
  match c,harness with
  | .typeError,false | .throwValue _,true => return emit t (.caught harness)
  | _,_ => none

inductive Caught (s : State) (q : Query) : Bool → State → Prop where
  | typeError : q.Checked s (.typeError,t) → Caught s q false (emit t (.caught false))
  | harness : q.Checked s (.throwValue v,t) → Caught s q true (emit t (.caught true))

theorem catches_iff {s q b t} : catches s b q = some t ↔ Caught s q b t := by
  constructor
  · intro ok
    obtain ⟨⟨c,u⟩,step,rest⟩ := unpack ok
    cases c with
    | normal => cases b <;> cases rest
    | typeError => cases b <;> cases rest; exact .typeError (Query.run_iff.mp step)
    | throwValue => cases b <;> cases rest; exact .harness (Query.run_iff.mp step)
  · intro p
    cases p with
    | typeError h | harness h => rw [catches,Query.run_iff.mpr h]; rfl

def step (s : State) : Command → Option State
  | .declare x v => start s x v
  | .define x k attrs => install s x k attrs
  | .writeSymbol x sym v => writeSymbol s x sym v
  | .truth a => assertValue s a (flag true) .truth
  | .same a v => assertValue s a v (.same v)
  | .throws b q => catches s b q

def Step (s : State) : Command → State → Prop
  | .declare x v,t => start s x v = some t
  | .define x k attrs,t => install s x k attrs = some t
  | .writeSymbol x sym v,t => writeSymbol s x sym v = some t
  | .truth a,t => Asserts s a (flag true) .truth t
  | .same a v,t => Asserts s a v (.same v) t
  | .throws b q,t => Caught s q b t

theorem step_iff {s c t} : step s c = some t ↔ Step s c t := by
  cases c with
  | truth | same => exact assertValue_iff
  | throws => exact catches_iff
  | _ => exact Iff.rfl
end JsProof.Test262.OwnCheck
