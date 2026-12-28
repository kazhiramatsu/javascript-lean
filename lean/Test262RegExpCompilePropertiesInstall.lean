import Test262RegExpCompilePropertiesPath

/-! Define every accessor with the ordinary two-pass operation.
The callability check uses the descriptor literal's function identities.
A successful result holds independently of the closures' effects. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileProperties
open Objects
open RegExpRecompile (Machine)
open Objects.Properties (defineProperties DefinesMany)
open Objects.Properties.NoCall (silent transfer_many)
open StringScripts (State World)

def callable (b : Bag) (_ : World) (fn : ObjectId) :=
  b.methods.any fun entry => entry.1 == fn

def applyBag (m : Machine) (b : Bag) (i : ObjectId) : Option Machine := do
  let (c,h) ← defineProperties (silent (callable b)) m.heap 3 i b.id
  if c = .normal (.object i) then some {m with heap := h} else none

def Applied (m : Machine) (b : Bag) (i : ObjectId) (t : Machine) :=
  t.slots = m.slots ∧ ∀ call : Calls State,
    DefinesMany ⟨call,callable b⟩ m.heap 3 i b.id (.normal (.object i),t.heap)

theorem applied (ok : applyBag m b i = some t) : Applied m b i t := by
  obtain ⟨⟨c,h⟩,run,rest⟩ := Assign.bind_some_iff.mp ok
  dsimp only at rest
  split at rest
  next eq =>
    rw [eq] at run
    cases rest
    exact ⟨rfl,fun call => transfer_many call run⟩
  next => cases rest

def install (name : String) (b : Bag) (m : Machine) (target : String) : Option Machine := do
  if definitions.all (test m.heap) then
    let i ← reference m target
    if test m.heap (RegExpBirth.lookup name b.id) then applyBag m b i else none
  else none

def Installed (name : String) (b : Bag) (m : Machine) (target : String) (t : Machine) :=
  Reads m.heap definitions ∧ ∃ i, Reference m target i ∧
    Read m.heap (RegExpBirth.lookup name b.id) ∧ Applied m b i t

theorem installed (ok : install name b m target = some t) : Installed name b m target t := by
  unfold install at ok
  split at ok
  next good =>
    obtain ⟨i,hit,done⟩ := Assign.bind_some_iff.mp ok
    split at done
    next bag => exact ⟨reads good,i,referenced hit,read bag,applied done⟩
    next => cases done
  next => cases ok

end JsProof.Test262.RegExpCompileProperties
