import Test262CallBaseRead

/-!
Object 1 provides the with environment. Method 2 and getter 3 close over the global record and each assigns its own this. Reading the attribute must execute the ordinary getter with object 1 as receiver. The initial object environment uses the real @@unscopables lookup path.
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

abbrev Events := List (Nat × V)
abbrev Store := Heap Events

def setup : Store :=
  ⟨[{ prototype := some 4, properties := [
      (key "viaMember",.data .undef true true false),
      (key "viaCall",.data .undef true true false),
      (key "obj",.data (.object 1) true true false)]},
     { prototype := some 4, properties := [
      (key "method",.data (.object 2) true true true),
      (key "attribute",.accessor (some 3) none true true)]},
     GeneratorMeta.fn 5 "method" 0,
     GeneratorMeta.fn 5 "get attribute" 0,
     {},{prototype := some 4}],[]⟩

def write (h : Store) (whereTo : Slot) (receiver : V) :=
  assign (context Events whereTo.name) [globalScope] globalScope (fun s => some (receiver,s)) h

def body (p : Program) (id : Nat) (receiver : V) (args : List V) (h : Store) :
    Option (Outcome Events V) := do
  guard args.isEmpty
  let slot ← match id with
    | 2 => some p.method
    | 3 => some p.getter
    | _ => none
  let (_,t) ← write h slot receiver
  pure (.normal .undef,{t with extra := t.extra ++ [(id,receiver)]})

def calls (p : Program) : Objects.Calls Events := fun f receiver args h =>
  match body p f receiver args h with
  | some out => out
  | none => (.throwValue .undef,h)

def ctx (p : Program) (x : String) : Env.Context Events :=
  {context Events x with calls := calls p}

def ops (p : Program) : Objects.Invocation.Operations Events :=
  ⟨⟨4,fun _ => none,fun s _ _ => s⟩,fun _ _ _ _ => none,fun _ id => id == 2 || id == 3,
    fun h id self args => body p id self args h⟩

def scope := [environment,globalScope]

def invoke (p : Program) :=
  dispatch (ops p) setup (target (ctx p "method") scope) []

def access (p : Program) (h : Store) :=
  fetch (ctx p "attribute") scope environment h

def read (slot : Slot) (h : Store) :=
  fetch (context Events slot.name) [globalScope] globalScope h

def first (p : Program) : Store :=
  let s := setup
  let g := s.nodes.headD {}
  let m := g.put (key p.method.name) (.data (.object 1) true true false)
  ⟨m::s.nodes.tail,[(2,.object 1)]⟩

def last (p : Program) : Store :=
  let s := first p
  let g := s.nodes.headD {}
  let n := g.put (key p.getter.name) (.data (.object 1) true true false)
  ⟨n::s.nodes.tail,s.extra ++ [(3,.object 1)]⟩

theorem methodFound (p : Program) :
    fetch (ctx p "method") scope environment setup = some (.object 2,setup) := rfl

theorem called (p : Program) : invoke p = some (.normal .undef,first p) := by
  apply supplied (ops:=ops p) (looked:=methodFound p) .done rfl
  cases p with
  | mk m g => cases m <;> rfl

theorem got (p : Program) : access p (first p) = some (.undef,last p) := by
  cases p with
  | mk m g => cases m <;> cases g <;> rfl

theorem invokedGetter (p : Program) :
    Objects.Get (calls p) (first p) 1 (key "attribute") (.object 1) (first p).nodes.length
      (.normal .undef,last p) := by
  apply Objects.get_iff.mpr
  cases p with
  | mk m g => cases m <;> cases g <;> rfl

end JsProof.Test262.CallBase
