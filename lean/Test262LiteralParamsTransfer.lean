import Test262CallParameter

/-!
A concise method is dispatched through an own data descriptor with its home object as receiver. The defaults and captured closures inspect neither this nor super. Only after verifying the method ticket can their argument, rest and activation rules be shared with expression functions. The generator runs parameter initialization before next.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralParams
open Values (Datum Text)
open GeneratorMeta (unpack repack)
open ParameterScope (Target Dispatch Ticket deliver)
open CallParameter (Output before installRest captureBody returnToScript evaluate interval)
def target (gen : Bool) : Target := .object (.method "m" gen)

def expected : Ticket := ⟨2,.object 0,[]⟩

theorem entry (gen : Bool) :
    (target gen).ticket none = some expected ∧ Dispatch (target gen) none expected ∧
      expected.receiver = .object 0 ∧ expected.args = [] ∧ expected.input = some .undef :=
  ⟨rfl,ParameterScope.dispatched rfl,rfl,rfl,rfl⟩

def collect (gen early : Bool) (s : Destructuring.State) :
    Option (Destructuring.Cursor × Destructuring.State) := do
  let ticket ← (target gen).ticket none
  let .object 0 := ticket.receiver | none
  let [] := ticket.args | none
  let (.ok c,t) ← (CallParameter.Rest.prior early).run s | none
  pure (c,t)

theorem method_arguments (gen early : Bool) (s : Destructuring.State) :
    collect gen early s = CallParameter.Rest.collect (.expr gen) early s := rfl

def methodAttempt (gen early : Bool) (outer inner : Datum) (step : Bool)
    (state : Destructuring.State) : Option Output := do
  let (c,t) ← collect gen early state
  let s ← before early outer
  let (.ok (),u) ← (CallParameter.Rest.element c).run t | none
  let p ← installRest early s inner
  let _ ← deliver (target gen).status step p.project
  let q ← captureBody early p
  returnToScript early q u

theorem transfer (gen early : Bool) (outer inner : Datum) (step : Bool)
    (s : Destructuring.State) :
    methodAttempt gen early outer inner step s =
      CallParameter.attempt (.expr gen) early outer inner step s := rfl

theorem composed {gen early step outer inner state out} :
    methodAttempt gen early outer inner step state = some out ↔
      Dispatch (target gen) none expected ∧ step = gen ∧
      out = ⟨outer,inner,inner,CallParameter.Rest.finalState state⟩ := by
  rw [transfer,CallParameter.attempt_iff]
  exact ⟨fun h => ⟨(entry gen).2.1,h⟩,fun h => h.2⟩

theorem deferred (early : Bool) (outer inner : Datum) (s : Destructuring.State) :
    methodAttempt true early outer inner false s = none := by
  rw [transfer]
  exact CallParameter.no_turn (.expr true) early outer inner s

theorem before_next (x y : Datum) :
    ∃ s t, before false x = some s ∧ installRest false s y = some t ∧
      CallParameter.invoke t "probeParam" = some y ∧
      CallParameter.invoke t "probeBody" = none ∧
      t.project.read "x" ParameterScope.globals = some (.value x) ∧
      deliver (target true).status false t.project = none ∧
      deliver (target true).status true t.project = some t.project := by
  obtain ⟨s,t,one,two,a,b,c⟩ := CallParameter.pending x y
  exact ⟨s,t,one,two,a,b,c,rfl,rfl⟩

theorem before_and_after (x y : Datum) :
    ∃ s t, before true x = some s ∧ installRest true s y = some t ∧
      CallParameter.invoke s "probe1" = some x ∧
      CallParameter.invoke t "probe1" = some y ∧
      CallParameter.invoke t "probe2" = some y ∧
      t.project.read "x" ParameterScope.globals = some (.value x) := ⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl⟩

def drive (gen early : Bool) (outer code : Text) (step : Bool) : Option Output := do
  let val ← evaluate (.expr gen) early code
  methodAttempt gen early (.text outer) (.text val) step {}

theorem drive_iff {gen early outer code step out} :
    drive gen early outer code step = some out ↔
      step = gen ∧ CallParameter.Trace (.expr gen) early outer code out := by
  constructor
  · intro done
    obtain ⟨v,ev,attempt⟩ := unpack done
    obtain ⟨_,requested,obs⟩ := composed.mp attempt
    exact ⟨requested,v,ev,obs⟩
  · rintro ⟨rfl,v,ev,obs⟩
    exact repack ev (composed.mpr ⟨(entry _).2.1,rfl,obs⟩)

end JsProof.Test262.LiteralParams
