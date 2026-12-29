import ObjectIdentityCompare
import ObjectArrayCreate
import Test262ReflectData
import Test262PropertyHelper

/-! Evaluate expressions left to right. Arrays and objects use distinct
allocations in the same heap. A separate symbol supply stores descriptions
without using them for identity. No coercion hooks are exposed. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ObjectIdentity
open Objects
open Values (Datum Text)
abbrev V := Objects.Value

inductive Term where
  | literal (v : Datum)
  | name (x : String)
  | empty
  | array (literal : Bool)
  | symbol (description : Option Text)
  | string (text : Text)
  | box (construct : Bool) (input : Term)
  deriving Repr, Lean.ToExpr

inductive Statement where
  | declare (x : String) (term : Term)
  | check (left right : Term) (expected : Bool)
  deriving Repr, Lean.ToExpr

structure State where
  locals : List (String × V) := []
  slots : List (ObjectId × V) := []
  descriptions : List (Option Text) := []

abbrev Store := Heap State

def ordinary : Object := {prototype := some 0}
def fresh : Store := ⟨[{},ordinary,ordinary,ordinary,ordinary,ordinary,ordinary],{}⟩

def wrapper : V → Option ObjectId
  | .primitive (.flag _) => some 2
  | .primitive (.number _) => some 3
  | .primitive (.text _) => some 4
  | .primitive (.big _) => some 5
  | .symbol _ => some 6
  | _ => none

def realm : Boxing.Realm State :=
  ⟨0,wrapper,fun s i v => {s with slots := (i,v)::s.slots}⟩

def mode (construct : Bool) : Boxing.Mode := if construct then .construct else .call

def token (h : Store) (d : Option Text) : V × Store :=
  (.symbol h.extra.descriptions.length,
    {h with extra := {h.extra with descriptions := d::h.extra.descriptions}})

theorem unique_symbol (h : Store) (d e : Option Text) :
    Identity.same (token h d).1 (token (token h d).2 e).1 = false := by
  cases hit : Identity.same (token h d).1 (token (token h d).2 e).1 with
  | false => rfl
  | true =>
    have bad := (Identity.symbols h.extra.descriptions.length (h.extra.descriptions.length+1)).mp hit
    exact False.elim (Nat.ne_of_lt (Nat.lt_succ_self _) bad)

def array (literal : Bool) :=
  if literal then Arrays.literal (some 1) [] else Arrays.construct (some 1) []

def evaluate (h : Store) : Term → Option (V × Store)
  | .literal v => some (.primitive v,h)
  | .name x => do return (← h.extra.locals.lookup x,h)
  | .empty =>
    let (i,t) := h.allocate ordinary
    some (.object i,t)
  | .array literal => do
    let (i,t) := h.allocate (← array literal)
    return (.object i,t)
  | .symbol d => some (token h d)
  | .string text => some (.primitive (.text text),h)
  | .box construct input => do
    let (v,t) ← evaluate h input
    let ⟨.normal i,u,_⟩ ← Boxing.run realm t (mode construct) v | none
    return (.object i,u)

inductive Evaluated : Store → Term → V → Store → Prop where
  | literal : Evaluated h (.literal v) (.primitive v) h
  | name : h.extra.locals.lookup x = some v → Evaluated h (.name x) v h
  | empty : h.allocate ordinary = (i,t) → Evaluated h .empty (.object i) t
  | arrayValue : array lit = some o → h.allocate o = (i,t) →
      Evaluated h (.array lit) (.object i) t
  | symbol : token h d = (v,t) → Evaluated h (.symbol d) v t
  | string : Evaluated h (.string s) (.primitive (.text s)) h
  | box : Evaluated h input v t →
      Boxing.Executes realm t (mode construct) v ⟨.normal i,u,events⟩ →
      Evaluated h (.box construct input) (.object i) u

theorem evaluated {h t : Store} {a : Term} {v : V} (ok : evaluate h a = some (v,t)) :
    Evaluated h a v t := by
  induction a generalizing v t with
  | literal => cases ok;exact .literal
  | name =>
    obtain ⟨_,look,done⟩ := Assign.bind_some_iff.mp ok
    cases done;exact .name look
  | empty => cases ok;exact .empty rfl
  | array =>
    obtain ⟨_,slot,done⟩ := Assign.bind_some_iff.mp ok
    cases done;exact .arrayValue slot rfl
  | symbol => exact .symbol (Option.some.inj ok)
  | string => cases ok;exact .string
  | box c a ih =>
    obtain ⟨⟨_,s⟩,prior,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨tag,u,_⟩,wrapped,done⟩ := Assign.bind_some_iff.mp more
    cases tag with
    | normal i => cases done;exact .box (ih prior) (Boxing.run_iff.mp wrapped)
    | _ => cases done

theorem Evaluated.run {h t : Store} {a : Term} {v : V} (ok : Evaluated h a v t) :
    evaluate h a = some (v,t) := by
  induction ok with
  | literal | string => rfl
  | name found => exact Assign.bind_some_iff.mpr ⟨_,found,rfl⟩
  | empty alloc => rw [evaluate,alloc]
  | arrayValue read alloc =>
    refine Assign.bind_some_iff.mpr ⟨_,read,?_⟩
    dsimp only
    rw [alloc];rfl
  | symbol found => rw [evaluate,found]
  | box _ built ih =>
    exact Assign.bind_some_iff.mpr ⟨_,ih,Assign.bind_some_iff.mpr ⟨_,Boxing.run_iff.mpr built,rfl⟩⟩

end JsProof.Test262.ObjectIdentity
