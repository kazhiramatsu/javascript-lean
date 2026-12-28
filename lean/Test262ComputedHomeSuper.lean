import Test262ComputedHomeStore

/-!
SuperRef.call chooses the current home prototype and forwards the original receiver, even when it differs from that home. The two parent bodies either return a suffix or write a word and a decimal integer to the outer binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedHome
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open Objects.Properties (Fields)
open ComputedOrder (Atom)
open ComputedAccess (fold Steps fold_iff)

open Objects.SuperRef (Pending Location)
open Objects.Compound.Property (Hooks Expression)

def text (s : Text) : V := .primitive (.text s)
def number (n : Nat) : V := .primitive (.number (.ofNat n))
def constant (x : V) : Expression State := fun h => some (.normal x,h)

def invalid (h : Store) : Objects.Outcome State V :=
  (.normal .undef,{h with extra := {h.extra with valid := false}})

def hooks : Hooks State where
  realm := ⟨0,fun _ => none,fun s _ _ => s⟩
  toKey := fun _ _ => none
  calls := fun _ _ _ h => invalid h

def args (first : Text) : Option Nat → List V
  | none => []
  | some n => [text first,number n]

def event (home : ObjectId) (self : V) (method : ObjectId) (first : Text)
    (rhs : Option Nat) := Event.mk home self method (args first rhs)

def record (h : Store) (e : Event) (cell : Option Text) : Store :=
  {h with extra := {h.extra with trace := e::h.extra.trace, cell := cell}}

def parent (home : ObjectId) (first : Text) (rhs : Option Nat)
    (h : Store) (fn self : V) : Option (Objects.Outcome State V) := do
  let .object id := fn | none
  let .parent body ← Classes.lookup id h.extra.code | none
  let e := event home self id first rhs
  match body,rhs with
  | .constant suffix,none =>
    pure (.normal (text suffix),record h e h.extra.cell)
  | .update sep,some n =>
    let result := first ++ sep ++ (Classes.WithComputed.Prim.natural n).string
    pure (.normal .undef,record h e (some result))
  | _,_ => none

def dispatch (h : Store) (home : ObjectId) (self : V) (first : Text) (rhs : Option Nat) :=
  Objects.SuperRef.call hooks home (constant self) (constant (text methodName))
    (parent home first rhs) h

theorem dynamic {h : Store} {home proto id o self}
    (hit : h.node home = some o) (edge : o.prototype = some proto)
    (lookup : Objects.Get hooks.calls h proto methodKey self h.nodes.length (.normal (.object id),h))
    (first : Text) (rhs : Option Nat) :
    dispatch h home self first rhs = parent home first rhs h (.object id) self := by
  let ref : Pending := ⟨.object proto,text methodName,self⟩
  let loc : Location := ⟨.object proto,methodKey,self⟩
  have resolved : Objects.SuperRef.resolve home (constant self) (constant (text methodName)) h =
      some (.normal ref,h) := by
    refine Objects.SuperRef.resolved.mpr ⟨h,o,rfl,rfl,hit,?_⟩
    rw [edge]; rfl
  have got : Objects.SuperRef.read hooks h ref = some (.normal (loc,.object id),h) :=
    Objects.SuperRef.normal_read.mpr ⟨proto,h,methodKey,h,rfl,rfl,lookup,rfl⟩
  rw [dispatch,Objects.SuperRef.call,resolved]
  change Objects.Compound.chain (Objects.SuperRef.read hooks h ref) _ = _
  rw [got]; rfl

theorem after_change {h home proto t id self}
    (changed : bindPrototype h home proto = some t)
    (lookup : Objects.Get hooks.calls t proto methodKey self t.nodes.length (.normal (.object id),t))
    (first : Text) (rhs : Option Nat) :
    dispatch t home self first rhs = parent home first rhs t (.object id) self := by
  obtain ⟨_,hit,edge⟩ := active_parent changed
  exact dynamic hit edge lookup first rhs

theorem read_call {h home self first id suffix}
    (body : Classes.lookup id h.extra.code = some (.parent (.constant suffix))) :
    parent home first none h (.object id) self =
      some (.normal (text suffix),record h (event home self id first none) h.extra.cell) := by
  rw [parent,body]; rfl

theorem write_call {h home self first id separator n}
    (body : Classes.lookup id h.extra.code = some (.parent (.update separator))) :
    parent home first (some n) h (.object id) self =
      some (.normal .undef,record h (event home self id first (some n))
        (some (first ++ separator ++ (Classes.WithComputed.Prim.natural n).string))) := by
  rw [parent,body]; rfl

end JsProof.Test262.ComputedHome
