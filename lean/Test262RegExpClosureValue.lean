import Test262RegExpProtocolRows

/-! Closed callback expressions. The source binder check separates
formal parameters from mutable captured bindings. Reads within a body
are restricted to ordinary properties and cannot invoke another
callback. A nested accessor fails this fragment's evaluator. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpClosures
open Objects
open Values (Datum)
open StringScripts (World State getter proto)
open PrimitiveHome (key)

structure Activation where
  self : Objects.Value
  args : List Objects.Value

def top : Activation := ⟨.undef,[]⟩

def localVar (h : World) (name : String) := h.extra.read name

def write (h : World) (name : String) (v : Objects.Value) : World :=
  (StringCast.Frame.write ⟨h,[]⟩ name v).heap

theorem read_back (h : World) (name : String) (v : Objects.Value) :
    localVar (write h name v) name = some v := StringCast.read_back ⟨h,[]⟩ name v

theorem frame (h : World) (name other : String) (v : Objects.Value) (ne : name ≠ other) :
    localVar (write h name v) other = localVar h other := by
  have different : (name == other) = false := decide_eq_false ne
  dsimp only [localVar,write,StringCast.Frame.write,StringScripts.State.read,
    StringScripts.State.binding]
  rw [List.find?_cons]
  dsimp only
  rw [different]
  rfl

inductive Base where
  | self
  | named (name : String)
  deriving Lean.ToExpr

def Base.value (a : Activation) (h : World) : Base → Option Objects.Value
  | .self => some a.self
  | .named name => localVar h name

def Base.id (a : Activation) (h : World) (b : Base) : Option ObjectId := do
  let .object i ← b.value a h | none
  return i

inductive Term where
  | datum (d : Datum)
  | variableName (name : String)
  | receiver
  | argument (n : Nat)
  | property (base : Base) (k : Key)
  | symbol
  | empty
  | index (d : Datum)
  deriving Lean.ToExpr

def named (i : ObjectId) (k : Key) (h : World) := StringMutation.read h i k

def formal : List Objects.Value → Nat → Objects.Value
  | [],_ => .undef
  | v :: _,0 => v
  | _ :: tail,n+1 => formal tail n

def term (a : Activation) (h : World) : Term → Option (Objects.Value × World)
  | .datum d => some (.primitive d,h)
  | .variableName name => do return (← localVar h name,h)
  | .receiver => some (a.self,h)
  | .argument n => some (formal a.args n,h)
  | .property b k => do named (← b.id a h) k h
  | .symbol => StringScripts.atom (.symbol none) h
  | .empty => some (StringScripts.fresh h (proto 0))
  | .index d => some (StringScripts.fresh h (proto 0 [(RegExpUnit.indexKey,.fresh (.primitive d))]))

theorem property_read (ok : term a h (.property b k) = some (v,t)) :
    ∃ i, b.id a h = some i ∧ h = t ∧
      Get getter h i k (.object i) 3 (.normal v,t) := by
  rw [term] at ok
  obtain ⟨i,id,read⟩ := Assign.bind_some_iff.mp ok
  exact ⟨i,id,(RegExpExecReuse.preserved read).symm,StringMutation.read_iff.mp read⟩

def increment (h : World) (name : String) : Option World := do
  let .primitive (.number v) ← localVar h name | none
  let .natural n := ArraySearch.truncate v | none
  if v = .ofNat n ∧ n < ArraySearch.limit then
    some (write h name (.primitive (.number (.ofNat (n+1)))))
  else none

theorem incremented (ok : increment h name = some t) :
    ∃ n, n < ArraySearch.limit ∧ localVar h name = some (.primitive (.number (.ofNat n))) ∧
      localVar t name = some (.primitive (.number (.ofNat (n+1)))) ∧ t.nodes = h.nodes := by
  unfold increment at ok
  obtain ⟨v,read,done⟩ := Assign.bind_some_iff.mp ok
  split at done
  next =>
    split at done
    next n _ =>
      split at done
      next yes =>
        cases done
        rw [yes.1] at read
        exact ⟨n,yes.2,read,read_back _ _ _,rfl⟩
      next => cases done
    next => cases done
  next => cases done

end JsProof.Test262.RegExpClosures
