import Test262SmCloseRules

/-!
The returned property of a nonterminal record is represented as a data field, not a protocol lookup. The supported driver sends one return or throw only after the initial suspension and may continue with additional ordinary pulls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClose
open Objects YieldDelegate
open Values (Text)
open GeneratorMeta (flag)

inductive Status where
  | start | waiting (r : Record) | closed

inductive Answer where
  | result (done : Bool) (v : V)
  | fault (e : Fault)

inductive Check where
  | normal
  | type
  | thrown (s : Text)
  | fields (done : Bool) (v : Text)
  deriving Lean.ToExpr

structure State where
  factory : Factory
  actual : Counts := {}
  expected : Counts := {}
  status : Status := .start

inductive Command where
  | create (f : Factory)
  | call (how : Method) (arg : Option Text) (check : Check)
  | equal (how : Method) (incr : Bool)
  deriving Lean.ToExpr

abbrev Program := List Command

def accepted : Check → Answer → Bool
  | .normal,.result .. => true
  | .type,.fault (.typeError _) => true
  | .thrown x,.fault (.user v) => HarnessSelf.equal (string x) v
  | .fields b x,.result d v => decide (b = d) && HarnessSelf.equal (string x) v
  | _,_ => false

def fields (f : Factory) : ObjectId → Option V
  | 6 => some .undef
  | 7 => fetched f.release .value
  | _ => none

def deliver (s : State) (r : Receipt Counts) : Option (Answer × State) := do
  match r.outcome with
  | .yield saved answer =>
    let v ← fields s.factory answer
    pure (.result false v,{s with actual := r.state, status := .waiting saved})
  | .abrupt problem =>
    pure (.fault problem,{s with actual := r.state, status := .closed})
  | .returned v =>
    pure (.result true v,{s with actual := r.state, status := .closed})
  | .normal _ =>
    pure (.result true .undef,{s with actual := r.state, status := .closed})

inductive Plan where
  | closed | live (p : Phase)

def plan (s : State) (how : Method) (arg : Option Text) : Option Plan :=
  match s.status,how,arg with
  | .closed,.next,none => some .closed
  | .start,.next,none => some (.live (.method 0))
  | .waiting saved,.next,none => some (.live (resume saved ⟨.next,.undef⟩))
  | .waiting saved,.leave,some x => some (.live (resume saved ⟨.leave,string x⟩))
  | .waiting saved,.raise,some x => some (.live (resume saved ⟨.raise,string x⟩))
  | _,_,_ => none

def invoke (s : State) (how : Method) (arg : Option Text) : Option (Answer × State) := do
  match ← plan s how arg with
  | .closed => pure (.result true .undef,s)
  | .live p => deliver s (← transact (host s.factory) s.actual p)

inductive Invoked (s : State) (how : Method) (arg : Option Text) : Answer × State → Prop where
  | closed (entered : plan s how arg = some .closed) : Invoked s how arg (.result true .undef,s)
  | live (entered : plan s how arg = some (.live p))
      (proof : Trace (host s.factory) s.actual p r)
      (done : deliver s r = some output) : Invoked s how arg output

theorem invoke_iff {s how arg output} : invoke s how arg = some output ↔ Invoked s how arg output := by
  constructor
  · intro ok
    obtain ⟨way,entry,ok⟩ := unpack ok
    cases way with
    | closed => cases ok;exact .closed entry
    | live p =>
      obtain ⟨receipt,ran,done⟩ := unpack ok
      exact .live entry (transact_iff.mp ran) done
  · intro evidence
    cases evidence with
    | closed entry => rw [invoke,entry];rfl
    | live entry proof done =>
      rw [invoke,entry]
      change (transact (host s.factory) s.actual _ >>= deliver s) = _
      rw [transact_iff.mpr proof];exact done

theorem closed (s : State) :
    invoke {s with status := .closed} .next none =
      some (.result true .undef,{s with status := .closed}) := rfl

theorem continued (b throws : Bool) (v : Option Text) (s : State) (x : Text) :
    let f := Factory.mk b throws (.fields false v)
    let st := {s with factory := f, status := .waiting captured}
    invoke st .leave (some x) = some (.result false (optional v),{st with actual := s.actual.bump .leave}) :=
  invoke_iff.mpr (.live rfl (ret_false b throws v s.actual (string x)) rfl)

end JsProof.Test262.SmClose
