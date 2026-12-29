import Test262JSONLive

/-! A callback installs a captured function as the getter of a later
member. The projected callable has a fresh identity in the initial
image. The only admitted call has no arguments and the same holder
as receiver. A fresh Test262Error escapes that call. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONGetter
open Objects
open Values (Text)
open GeneratorMeta (V Store)
open JSONReviver (inRange)

def live := (ModuleJSON.Data.initial.allocate ModuleJSON.Data.Shape.record.base).2

theorem prior : JSONHeap.Created live :=
  .append .seed (.empty (kind:=.record))

inductive Phase where
  | ready
  | installed (holder : ObjectId) (earlier : Text)
  | called (receiver : ObjectId) (earlier : Text)

def getter : Calls Phase := fun fn self args h =>
  match fn,self,args,h.extra with
  | 2,.object i,[],.installed holder earlier =>
    if holder = i then JSONLive.raised {h with extra := .called i earlier}
    else (.typeError,h)
  | _,_,_,_ => (.typeError,h)

def fields : Objects.Properties.Fields := {getter := some (some 2)}

theorem changes_kind {o : Object} {k : Key} {v : V} (slot : o.own k = some (.fresh v)) :
    ∃ after, Objects.Properties.Applied o k fields after ∧
      after.own k = some (.accessor (some 2) none true true) ∧
      ∀ q, q ≠ k → after.own q = o.own q := by
  let d := Descriptor.accessor (some 2) none true true
  have step : Objects.Properties.Applied o k fields (Objects.Properties.install o k d) := by
    apply Objects.Properties.define_iff.mp
    rw [Objects.Properties.define,slot]
    rfl
  exact ⟨_,step,Objects.Properties.install_own _ _ _,step.frame.2.2⟩

def callback (target : Text) (input : Store) (s : Heap Phase) (i : ObjectId)
    (earlier : Text) (_ : V) : Option (Outcome Phase V) := do
  let .ready := s.extra | none
  let o ← s.node i
  guard (inRange input i o target)
  match Objects.Properties.define o (.string target) fields with
  | none => return (.typeError,s)
  | some after => return (.normal .undef,{s.setNode i after with extra := .installed i earlier})

def world (target : Text) (source : Store) :=
  JSONReviver.ordinary source getter (callback target source)

theorem called {s : Heap Phase} {i o k earlier}
    (node : s.node i = some o) (installed : s.extra = .installed i earlier)
    (slot : o.own k = some (.accessor (some 2) none true true)) :
    Get getter s i k (.object i) 1
      (JSONLive.raised {s with extra := Phase.called i earlier}) := by
  have call : getter 2 (.object i) [] s =
      JSONLive.raised {s with extra := Phase.called i earlier} := by
    unfold getter
    rw [installed]
    exact ite_eq_left (Eq.refl i)
  rw [← call]
  exact ⟨_,.own node slot,.getter⟩

end JsProof.Test262.JSONGetter
