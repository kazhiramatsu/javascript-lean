import Test262KeyedValid

/-!
Short kernel certificates for independent lexical slices. Every cut
is a literal line feed, checked against the source. A Set block may end
after the second successful membership check. The exact trace for this
variant has no trailing size observation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedValid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Segments
open Keyed.RoundTrip (Trace singleton Action set_constructor)
open KeyedTable.Read (take word)

def shortActions (id : ObjectId) (x : V) : List Action :=
  [(.store x .undef,.object id),(.store x .undef,.object id),
   (.size,num 1),(.has x,flag true),(.remove x,flag true),(.size,num 0),
   (.store x .undef,.object id),(.has x,flag true)]

theorem before_size (id : ObjectId) (x : V) :
    shortActions id x ++ [(.size,num 1)] = Keyed.RoundTrip.setActions id x := rfl

theorem short_trace (reg : Keyed.Registered) (id : ObjectId) (x : V) :
    Trace reg .set id [] (shortActions id x) (none::singleton x (Keyed.canonical x)) := by
  open Keyed.RoundTrip in
  exact .next (.stored rfl)
    (.next (replaced rfl x (Keyed.canonical x) .undef)
    (.next (.size rfl)
    (.next (.has (singleton_hit rfl x (Keyed.canonical x)))
    (.next (erased rfl x (Keyed.canonical x))
    (.next (.size rfl)
    (.next (.stored rfl)
    (.next (.has (hole_hit rfl x (Keyed.canonical x))) .done)))))))

inductive Test where
  | full (b : Block)
  | shortSet (name : String)
  deriving Repr, Lean.ToExpr

def Test.input : Test → String
  | .full b => b.key
  | .shortSet x => x

def Observes (v : V) : Test → Prop
  | .full b => Round v b.kind
  | .shortSet _ => ∀ reg id,
    (∀ get, Keyed.Consumes get reg .set id [] [v,v] (singleton v (Keyed.canonical v))) ∧
    Trace reg .set id [] (shortActions id v) (none::singleton v (Keyed.canonical v))

theorem observes (v : V) (test : Test) : Observes v test := by
  cases test with
  | full b => exact round_all v b.kind
  | shortSet => exact fun reg id => ⟨fun get => set_constructor get v,short_trace reg id v⟩

def setPrefix (x k : String) : List KeyedTable.Read.Atom :=
  Read.size x 1 ++ Read.query x "has" k "true" ++ Read.remove x k ++ Read.size x 0 ++
    [.word x,.dot,.word "add",.lp,.word k,.rp,.semi] ++ Read.query x "has" k "true"

theorem same_set_prefix (x k : String) : setPrefix x k ++ Read.size x 1 = Read.setSequence x k :=
  rfl

def shortSet (ts : Tokens) : Option Test := do
  let (x,ts) ← word (← take [.lc,.word "const"] ts)
  guard (Realm.available x)
  let (k,ts) ← word (← take [.eq,.word "new",.word "Set",.lp,.lb] ts)
  guard (decide (k ≠ x))
  let ts ← take [.comma,.word k,.rb,.rp,.semi] ts
  let ts ← take [.rc] (← take (setPrefix x k) ts)
  guard (ts.isEmpty || (take [.semi] ts).any List.isEmpty)
  return .shortSet k

inductive Item where
  | gap
  | decl (d : Declaration)
  | test (b : Test)
  deriving Repr, Lean.ToExpr

def decode (text : String) : Option Item := do
  let ts ← Read.lex text
  if ts.isEmpty then return .gap
  if let some (d,[]) := Read.entry ts then return .decl d
  if let some b := Read.block ts then return .test (.full b)
  return .test (← shortSet ts)

def join : List String → String
  | [] => ""
  | [s] => s
  | s::x::xs => s ++ "\n" ++ join (x::xs)

structure Certified where
  raw : String
  item : Item
  decoded : decode raw = some item

def next (g : Scope) (seen : Bool) : Item → Option (Scope × Bool)
  | .gap => some (g,seen)
  | .decl d => do
    guard (decide (seen = false))
    return (← extend g d,false)
  | .test b => do
    let _ ← read g b.input
    return (g,true)

def check (g : Scope) (seen : Bool) : List Item → Bool
  | [] => seen
  | i::is => match next g seen i with
    | none => false
    | some (t,h) => check t h is

inductive Checked (choose : Choices) : Scope → Bool → List String → Prop
  | done : Checked choose g true []
  | gap : decode s = some .gap → Checked choose g seen ss → Checked choose g seen (s::ss)
  | decl : decode s = some (.decl d) → Realm.available d.name = true → read g d.name = none →
      Initialized choose g d.init (v.value choose) →
      Checked choose ((d.name,v)::g) false ss → Checked choose g false (s::ss)
  | test : decode s = some (.test b) → read g b.input = some v → Observes (v.value choose) b →
      Checked choose g true ss → Checked choose g seen (s::ss)

theorem verified {pieces : List Certified} {g : Scope} {seen : Bool}
    (ok : check g seen (pieces.map Certified.item) = true) (choose : Choices) :
    Checked choose g seen (pieces.map Certified.raw) := by
  induction pieces generalizing g seen with
  | nil =>
    change seen = true at ok
    cases ok;exact .done
  | cons piece rest ih =>
    obtain ⟨s,item,decode⟩ := piece
    rw [List.map_cons,check] at ok
    dsimp only at ok
    cases pair : next g seen item with
    | none => rw [pair] at ok;cases ok
    | some z =>
      obtain ⟨t,h⟩ := z
      rw [pair] at ok
      have tail := ih ok
      cases item with
      | gap => cases pair;exact .gap decode tail
      | decl d =>
        obtain ⟨_,first,more⟩ := unpack pair
        obtain ⟨_,inited,done⟩ := unpack more
        obtain ⟨_,fresh,more⟩ := unpack inited
        obtain ⟨_,made,eq⟩ := unpack more
        cases eq;cases done
        have no : seen = false := of_decide_eq_true (guarded first)
        cases no
        obtain ⟨available,absent⟩ := Bool.and_eq_true_iff.mp (guarded fresh)
        exact .decl decode available (Option.isNone_iff_eq_none.mp absent)
          (prepare_sound made choose) tail
      | test b =>
        obtain ⟨v,found,eq⟩ := unpack pair
        cases eq
        exact .test decode found (observes (v.value choose) b) tail

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ header parts, effective = script strict (header ++ join parts) ∧
    headerOK header = true ∧ ∀ choose, Checked choose [] false parts

theorem passBoth {src header body : String} {pieces : List Certified}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (source : body = join (pieces.map Certified.raw))
    (checked : check [] false (pieces.map Certified.item) = true)
    (mode : Bool) : Pass mode (script mode src) :=
  ⟨header,_,congrArg (script mode) (bind.trans (congrArg (header ++ ·) source)),
    comment,verified checked⟩

end Segments
end JsProof.Test262.KeyedValid
