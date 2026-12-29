import Test262CallBaseHeap

/-!
Every successful run reached two distinct global slots, with an ordered pair of calls to the original binding object. Masking the method in @@unscopables instead forces resolution to bypass that record.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallBase
open Values (Text)
open GeneratorMeta (V key ascii unpack repack)
open Objects (ObjectId Heap Object Descriptor Outcome)
open Objects.Compound
open Objects.CallSequence (Target Action Argument Collected dispatch)
open WithEval (claim fetch assign context environment globalScope)

def observed (p : Program) (slot : Slot) :=
  read slot (last p) = some (.object 1,last p)

theorem slotResult (p : Program) (slot : Slot) :
    observed p slot ↔ p.method = slot ∨ p.getter = slot := by
  cases p with
  | mk m g =>
    cases m <;> cases g <;> cases slot <;>
      first
      | exact ⟨fun _ => .inl rfl,fun _ => rfl⟩
      | exact ⟨fun _ => .inr rfl,fun _ => rfl⟩
      | constructor
        · intro bad; cases bad
        · intro bad; cases bad <;> contradiction

def check (p : Program) := decide (p.method ≠ p.getter)

theorem disjoint (p : Program) :
    check p = true ↔ observed p .call ∧ observed p .member := by
  rw [slotResult,slotResult]
  cases p with
  | mk m g => cases m <;> cases g <;> decide

structure Effects (p : Program) : Prop where
  object : fetch (ctx p "obj") [globalScope] globalScope setup = some (.object 1,setup)
  resolves : Env.Resolves (ctx p "method") setup scope (.normal (some environment),setup)
  method : Objects.CallSequence.Dispatched (ops p) setup
    (target (ctx p "method") scope) [] (.normal .undef,first p)
  afterCall : (first p).extra = [(2,.object 1)]
  visible : Env.Resolves (ctx p "attribute") (first p) scope (.normal (some environment),first p)
  accessed : access p (first p) = some (.undef,last p)
  getter : Objects.Get (calls p) (first p) 1 (key "attribute") (.object 1)
    (first p).nodes.length (.normal .undef,last p)
  order : (last p).extra = [(2,.object 1),(3,.object 1)]
  both : observed p .call ∧ observed p .member

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  constructor
  · intro ok
    exact ⟨rfl,Env.resolve_iff.mp rfl,Objects.CallSequence.dispatch_iff.mp (called p),rfl,
      Env.resolve_iff.mp rfl,got p,invokedGetter p,rfl,(disjoint p).mp ok⟩
  · intro ok
    exact (disjoint p).mpr ok.both

def hidden : Store :=
  let mask : Object := {properties := [(key "method",.fresh (.primitive (.flag true)))]}
  let holder := setup.nodes.tail.headD {}
  let holder := holder.put (.symbol 0) (.fresh (.object 6))
  ⟨setup.nodes.set 1 holder ++ [mask],[]⟩

theorem blocked (p : Program) :
    Env.has (ctx p "method") hidden environment = some (.normal false,hidden) ∧
    target (ctx p "method") scope hidden = target (ctx p "method") [globalScope] hidden :=
  ⟨rfl,masked (r:=environment) (t:=hidden) rfl⟩

end JsProof.Test262.CallBase
