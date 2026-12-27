import Test262AsyncFactoryDynamic
import Test262AsyncConstructForeign

/-!
The two-realm substrate shares GetPrototypeFromConstructor with
the async generator model. Async functions allocate no per-function
prototype object. Each primitive substitution is rechecked after its
predecessors on the same mutable newTarget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFactory.Foreign
open GeneratorMeta (V World functionCtor functionProto key unpack)
open AsyncConstruct.Foreign (Sample bObject bFunction bFunctionCtor bBase bCtor target targetProto)

def pair (v : V) : World :=
  let s := AsyncConstruct.Foreign.pair v
  let h := s.heap.setNode ctor (constructorObject functionCtor base)
  let h := h.setNode base (baseObject functionProto ctor)
  let h := h.setNode bCtor (constructorObject bFunctionCtor bBase)
  let h := h.setNode bBase (baseObject bFunction bCtor)
  {s with heap := h,slots := [(ctor,.ctor),(bCtor,.ctor)] ++ s.slots}

def fresh := pair (.object targetProto)

theorem lookups :
    fresh.data base (key "constructor") = some (.object ctor) ∧
    fresh.data bBase (key "constructor") = some (.object bCtor) ∧
    fresh.parent bBase = some (.object bFunction) ∧ fresh.parent base = some (.object functionProto) ∧
    fresh.data bCtor (key "prototype") = some (.object bBase) ∧
    fresh.data ctor (key "prototype") = some (.object base) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem replace (old new : V) :
    AsyncConstruct.Foreign.put (pair old) target "prototype" new = some (pair new) ∧
    Objects.Set GeneratorMeta.poisonCall (pair old).heap target (key "prototype") new
      (.object target) 12 (.normal true,(pair new).heap) ∧
    Objects.Get GeneratorMeta.poisonCall (pair new).heap target (key "prototype")
      (.object target) 12 (.normal new,(pair new).heap) :=
  ⟨rfl,Objects.set_iff.mpr rfl,Objects.get_iff.mpr rfl⟩

def reflect (h : World) : Option (Nat × World) := do
  let code ← compile []
  let proto ← AsyncConstruct.Foreign.getProto h
  pure (allocate h proto "anonymous" code.names.length)

theorem direct (id : Nat) :
    reflect (pair (.object id)) = some (allocate (pair (.object id)) id "anonymous" 0) := rfl

theorem primitive (v : Values.Datum) (id : Nat) :
    reflect (pair (.primitive v)) =
      some (allocate (pair (.primitive v)) bBase "anonymous" 0) ∧
    reflect (pair (.symbol id)) = some (allocate (pair (.symbol id)) bBase "anonymous" 0) ∧
    bBase ≠ base := ⟨rfl,rfl,by decide⟩

structure Note where
  written : Sample
  actual : V
  owns : Bool
  deriving Repr, DecidableEq

def expected (test : Sample) : Note := ⟨test,.object bBase,false⟩

def trial (h : World) (test : Sample) : Option (World × Note) := do
  let (v,h) := test.eval h
  let t ← AsyncConstruct.Foreign.put h target "prototype" v
  let (id,u) ← reflect t
  let actual ← u.parent id
  let expected ← u.data bCtor (key "prototype")
  guard (actual = expected)
  let owns ← u.has id (key "prototype")
  pure (u,⟨test,actual,owns⟩)

theorem first (old : V) (test : Sample) :
    ∃ t, trial (pair old) test = some (t,expected test) := by
  cases test <;> exact ⟨_,rfl⟩

def run (h : World) : List Sample → Option (World × List Note)
  | [] => some (h,[])
  | x::xs => do
    let (t,event) ← trial h x
    let (u,events) ← run t xs
    pure (u,event::events)

inductive Runs : World → List Sample → World → List Note → Prop where
  | done : Runs h [] h []
  | next : trial h x = some (t,e) → Runs t xs u events → Runs h (x::xs) u (e::events)

theorem run_iff {h u : World} {xs : List Sample} {events : List Note} :
    run h xs = some (u,events) ↔ Runs h xs u events := by
  constructor
  · intro ok
    induction xs generalizing h events with
    | nil => cases ok; exact .done
    | cons x xs ih =>
      obtain ⟨⟨t,event⟩,one,ok⟩ := unpack ok
      obtain ⟨⟨v,more⟩,after,ok⟩ := unpack ok
      cases ok
      exact .next one (ih after)
  · intro steps
    induction steps with
    | done => rfl
    | next first _ ih =>
      rw [run,first]
      change (run _ _ >>= _) = _
      rw [ih]; rfl

theorem all_observed {h u : World} {xs : List Sample} {events : List Note}
    (steps : Runs h xs u events) : events.length = xs.length := by
  induction steps with
  | done => rfl
  | next _ _ ih => exact congrArg Nat.succ ih

end JsProof.Test262.AsyncFactory.Foreign
