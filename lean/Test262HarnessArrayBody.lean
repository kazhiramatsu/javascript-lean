import Test262HarnessArrayAssert
import ObjectStringSearch

/-!
Allocate distinct array receivers and a registry for fresh symbols.
A shared object is looked up by identity. Spread reads on the fixture
supply the actual parameter list of a zero-formal function. No named
parameter can alias an indexed arguments property.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessArray
open Objects Values
open Objects.Assign (indexKey lengthKey)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open TryCatch (World)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

inductive Item where
  | data (x : Datum)
  | shared
  | symbol (desc : Option Text)
  deriving Lean.ToExpr

inductive Name where
  | first | second | fixture | args
  deriving DecidableEq, Lean.ToExpr

inductive Operand where
  | missing | nil
  | array (entries : List (Option Item))
  | ordinary (entries : List Item)
  | binding (name : Name)
  deriving Lean.ToExpr

structure State where
  heap : World := HarnessSelf.initial
  names : Registry := []
  variables : List (Name × Receiver) := []
  shared : Option V := none

def State.find (s : State) (k : Name) : Option Receiver := do
  let (_,r) ← s.variables.find? (fun p => decide (p.1 = k))
  return r

def State.register (s : State) (k : Name) (r : Receiver) : Option State := do
  guard ((s.find k).isNone)
  return {s with variables := (k,r) :: s.variables}

def item (s : State) : Item → Option (V × State)
  | .data x => some (.primitive x,s)
  | .shared => do return (← s.shared,s)
  | .symbol d => some (.symbol s.names.length,{s with names := s.names ++ [d]})

def entries (s : State) : List (Option Item) → Option (Arrays.Slots × State)
  | [] => some ([],s)
  | none::rest => do
    let (vs,t) ← entries s rest
    return (none::vs,t)
  | some x::rest => do
    let (v,t) ← item s x
    let (vs,u) ← entries t rest
    return (some v::vs,u)

def input (s : State) : Operand → Option (Input × State)
  | .missing => some (.missing,s)
  | .nil => some (.nil,s)
  | .binding k => do return (.ref (← s.find k),s)
  | .array xs => do
    let (vs,t) ← entries s xs
    let (a,h) ← literal t.heap vs
    return (.ref a,{t with heap := h})
  | .ordinary xs => do
    let (vs,t) ← entries s (xs.map some)
    let (a,h) := arrayLike t.heap (vs.map (fun v => v.getD .undef))
    return (.ref a,{t with heap := h})

def spread (h : World) (r : Receiver) : Nat → Nat → Option (List V)
  | _,0 => some []
  | i,n+1 => do
    let value ← read h r.id (indexKey i)
    return value :: (← spread h r (i+1) n)

inductive Spreads (h : World) (r : Receiver) : Nat → Nat → List V → Prop where
  | done : Spreads h r i 0 []
  | next : observes h r i x → Spreads h r (i+1) n xs → Spreads h r i (n+1) (x::xs)

theorem spread_sound {h r i n vs} (ok : spread h r i n = some vs) : Spreads h r i n vs := by
  induction n generalizing vs i with
  | zero => cases ok; exact .done
  | succ n ih =>
    rw [spread] at ok
    obtain ⟨x,getX,rest⟩ := unpack ok
    obtain ⟨xs,tail,eq⟩ := unpack rest
    cases eq
    exact .next (read_get getX) (ih tail)

def invoke (s : State) : Option State := do
  let r ← s.find .fixture
  sized s.heap r
  let xs ← spread s.heap r 0 r.count
  let (obj,h) := arguments s.heap xs
  State.register {s with heap := h} .args obj

theorem invoked {s t} (ok : invoke s = some t) :
    ∃ r vs, s.find .fixture = some r ∧ Sized s.heap r ∧ Spreads s.heap r 0 r.count vs ∧
      let (obj,h) := arguments s.heap vs
      State.register {s with heap := h} .args obj = some t := by
  unfold invoke at ok
  obtain ⟨r,found,rest⟩ := unpack ok
  obtain ⟨_,len,tail⟩ := unpack rest
  obtain ⟨vs,spreadOk,done⟩ := unpack tail
  exact ⟨r,vs,found,length_ok len,spread_sound spreadOk,done⟩

structure Test where
  actual : Operand
  expected : Operand
  message : Message
  deriving Lean.ToExpr

def compare (s : State) (p : Test) : Option (Decision × State) := do
  let (a,t) ← input s p.actual
  let (b,u) ← input t p.expected
  let names := match p.message with
    | .symbol m => u.names ++ [some m]
    | _ => u.names
  let result ← judge names u.heap (diagnostic p.message) a b
  return (result,{u with names})

theorem symbol_identity (s : State) (x y : Option Text) :
    ∃ a t b u, item s (.symbol x) = some (a,t) ∧ item t (.symbol y) = some (b,u) ∧ a ≠ b := by
  refine ⟨_,_,_,_,rfl,rfl,?_⟩
  intro eq
  have inconsistent := Value.symbol.inj eq
  rw [List.length_append] at inconsistent
  exact Nat.ne_of_lt (Nat.lt_succ_self _) inconsistent

end JsProof.Test262.HarnessArray
