import ObjectRegExpMatchAll
import Test262RegExpExecReuseRun

/-! Direct and borrowed @@matchAll entry points start in a fresh realm
projection. The complete chain of ordinary reads is repeated at every
use. An unmodeled getter at a lookup point makes the script unsupported. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpMatch
open Objects
open Values (Text)
open StringScripts (State World getter proto)
open RegExpIterator (symbolId globalId callId functionPrototype)
open StringMatchIterator (ctor native)
open PrimitiveHome (key)

def symbols := proto functionPrototype
  [(key "matchAll",.data (.symbol Symbols.Constant.matchAll.id) false false false),
   (key "match",.data (.symbol Symbols.Constant.matching.id) false false false),
   (key "species",.data (.symbol Symbols.Constant.species.id) false false false)]

def function := proto functionPrototype
  [(Assign.lengthKey,.data (.primitive (.number (.ofNat 1))) false false true),
   (key "name",.data (.primitive (.text (Assignments.ascii "[Symbol.matchAll]"))) false false true)]

def initial : StringFlags.Realm :=
  let h := RegExpIterator.initial.heap.setNode symbolId symbols
  let t := h.setNode StringFlags.matchAll function
  {RegExpIterator.initial with heap := t}

def literal (flags : Text) := StringFlags.create initial flags

def literalId : ObjectId := 46

theorem allocated (flags : Text) :
    (literal flags).1 = literalId ∧ initial.heap.node literalId = none ∧
    (literal flags).2.heap.node literalId = some StringFlags.literal ∧
    StringFlags.original (literal flags).2.scope literalId = some flags :=
  ⟨rfl,(StringFlags.fresh initial flags).1,(StringFlags.fresh initial flags).2.1,
    (StringFlags.fresh initial flags).2.2.1⟩

structure Lookup where
  base : ObjectId
  key : Key
  value : Objects.Value

def Lookup.check (x : Lookup) (h : World) :=
  match StringMutation.read h x.base x.key with
  | some (v,_) => decide (x.value = v)
  | none => false

def Lookup.Read (x : Lookup) (h : World) :=
  Get getter h x.base x.key (.object x.base) 3 (.normal x.value,h)

theorem Lookup.read {x : Lookup} (ok : x.check h = true) : x.Read h := by
  unfold check at ok
  split at ok
  next v t found =>
    have same := RegExpExecReuse.preserved found
    have val := of_decide_eq_true ok
    subst t v
    exact StringMutation.read_iff.mp found
  next => cases ok

def resolve (h : World) : List Lookup → Bool
  | [] => true
  | x :: xs => x.check h && resolve h xs

inductive Resolved (h : World) : List Lookup → Prop where
  | nil : Resolved h []
  | cons : x.Read h → Resolved h xs → Resolved h (x :: xs)

theorem resolved (ok : resolve h xs = true) : Resolved h xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .cons (x.read first) (ih rest)

def symbol (name : String) (index : SymbolId) : List Lookup :=
  [⟨globalId,key "Symbol",.object symbolId⟩,⟨symbolId,key name,.symbol index⟩]

def method (i : ObjectId) :=
  symbol "matchAll" Symbols.Constant.matchAll.id ++
    [⟨i,StringFlags.matchingKey,.object StringFlags.matchAll⟩]

def loan : List Lookup :=
  [⟨globalId,key "RegExp",.object ctor⟩,
   ⟨ctor,key "prototype",.object StringFlags.prototype⟩] ++
   method StringFlags.prototype ++ [⟨StringFlags.matchAll,key "call",.object callId⟩]

abbrev Construct :=
  World → ObjectId → ObjectId → Text → Option (Outcome State RegExpMatchAll.Matcher)

def operations (scope : StringFlags.Scope) (extra : Option ObjectId) (build : Construct) :
    RegExpMatchAll.Ops State where
  species := ⟨ctor,Symbols.Constant.species.id,native scope,3,
    fun _ i => decide (i = ctor ∨ extra = some i)⟩
  strings := (StringFlags.ops scope).strings
  setter := getter
  flagsGetter := StringFlags.accessor
  iteratorPrototype := RegExpIterator.prototype
  construct := build

end JsProof.Test262.RegExpMatch
