import ObjectTypedArray
import Test262ConstructorCalls

/-! ECMA-262 (2025) §§18, 23.2.1–3 and 23.2.6. Initial %TypedArray%
functions in a realm with unmodified intrinsics. %Symbol.iterator% on the
prototype shares the entry for values. The two bracketed symbol keys
belong only to the internal table. The reader distinguishes symbol access
from a string property bearing the same spelling. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayBrands
open Objects TypedArrays

inductive Site where
  | constructor | prototype | getter | species
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Route where
  | from | of | identity
  | validate | slot | comparator | generic
  | buffer | byteLength | byteOffset | length | tag
  deriving Repr, DecidableEq, Lean.ToExpr

structure Entry where
  slot : Nat
  site : Site
  key : String
  arity : Nat
  route : Route
  deriving Repr, DecidableEq, Lean.ToExpr

def entries : List Entry :=
  [ ⟨0,.constructor,"from",1,.from⟩,
    ⟨1,.constructor,"of",0,.of⟩,
    ⟨2,.species,"[Symbol.species]",0,.identity⟩,
    ⟨3,.prototype,"at",1,.validate⟩,
    ⟨4,.prototype,"copyWithin",2,.validate⟩,
    ⟨5,.prototype,"entries",0,.validate⟩,
    ⟨6,.prototype,"every",1,.validate⟩,
    ⟨7,.prototype,"fill",1,.validate⟩,
    ⟨8,.prototype,"filter",1,.validate⟩,
    ⟨9,.prototype,"find",1,.validate⟩,
    ⟨10,.prototype,"findIndex",1,.validate⟩,
    ⟨11,.prototype,"findLast",1,.validate⟩,
    ⟨12,.prototype,"findLastIndex",1,.validate⟩,
    ⟨13,.prototype,"forEach",1,.validate⟩,
    ⟨14,.prototype,"includes",1,.validate⟩,
    ⟨15,.prototype,"indexOf",1,.validate⟩,
    ⟨16,.prototype,"join",1,.validate⟩,
    ⟨17,.prototype,"keys",0,.validate⟩,
    ⟨18,.prototype,"lastIndexOf",1,.validate⟩,
    ⟨19,.prototype,"map",1,.validate⟩,
    ⟨20,.prototype,"reduce",1,.validate⟩,
    ⟨21,.prototype,"reduceRight",1,.validate⟩,
    ⟨22,.prototype,"reverse",0,.validate⟩,
    ⟨23,.prototype,"set",1,.slot⟩,
    ⟨24,.prototype,"slice",2,.validate⟩,
    ⟨25,.prototype,"some",1,.validate⟩,
    ⟨26,.prototype,"sort",1,.comparator⟩,
    ⟨27,.prototype,"subarray",2,.slot⟩,
    ⟨28,.prototype,"toLocaleString",0,.validate⟩,
    ⟨29,.prototype,"toReversed",0,.validate⟩,
    ⟨30,.prototype,"toSorted",1,.comparator⟩,
    ⟨31,.prototype,"toString",0,.generic⟩,
    ⟨32,.prototype,"values",0,.validate⟩,
    ⟨33,.prototype,"with",2,.validate⟩,
    ⟨34,.getter,"buffer",0,.buffer⟩,
    ⟨35,.getter,"byteLength",0,.byteLength⟩,
    ⟨36,.getter,"byteOffset",0,.byteOffset⟩,
    ⟨37,.getter,"length",0,.length⟩,
    ⟨38,.getter,"[Symbol.toStringTag]",0,.tag⟩ ]

def Entry.method (entry : Entry) : Properties.Method :=
  let owner := match entry.site with
    | .constructor | .species => ["TypedArray"]
    | .prototype | .getter => ["TypedArray","prototype"]
  let name := match entry.site with
    | .getter | .species => "get " ++ entry.key
    | _ => entry.key
  ⟨owner,entry.key,name,entry.arity⟩

def Entry.data (entry : Entry) : Bool :=
  match entry.site with
  | .constructor | .prototype => true
  | _ => false

private def collect : List Entry → Properties.Table
  | [] => []
  | entry :: rest =>
    if entry.data then entry.method :: collect rest else collect rest

def table : Properties.Table := collect entries

theorem sizes : entries.length = 39 ∧ table.length = 33 := ⟨rfl,rfl⟩

private def findEntry (site : Site) (key : String) : List Entry → Option Entry
  | [] => none
  | e :: es => if e.site = site ∧ e.key = key then some e else findEntry site key es

private def atIndex : List Entry → Nat → Option Entry
  | [],_ => none
  | x :: _,0 => some x
  | _ :: xs,n+1 => atIndex xs n

def resolve (site : Site) (key : String) := findEntry site key entries

def methodAt (slot : Nat) := atIndex entries slot

variable {e f : Entry} {site : Site} {key : String}

private theorem findEntry_sound {es : List Entry} (found : findEntry site key es = some e) :
    e ∈ es ∧ e.site = site ∧ e.key = key := by
  induction es with
  | nil => cases found
  | cons x xs ih =>
    rw [findEntry] at found
    split at found
    · rename_i yes
      cases found
      exact ⟨.head _,yes⟩
    · obtain ⟨mem,rest⟩ := ih found
      exact ⟨.tail _ mem,rest⟩

theorem resolve_sound (found : resolve site key = some e) :
    e ∈ entries ∧ e.site = site ∧ e.key = key := findEntry_sound found

-- All entries resolve uniquely by both address and property. Each
-- closed reduction is paid once by the module, independently of a case.
private theorem stable :
    entries.all (fun entry => decide (resolve entry.site entry.key = some entry ∧
      methodAt entry.slot = some entry)) = true := by rfl

theorem entry_stable (member : e ∈ entries) :
    resolve e.site e.key = some e ∧ methodAt e.slot = some e :=
  of_decide_eq_true ((Values.checked_all _ _).mp stable e member)

theorem resolve_iff :
    resolve site key = some e ↔ e ∈ entries ∧ e.site = site ∧ e.key = key := by
  refine ⟨resolve_sound,?_⟩
  rintro ⟨member,rfl,rfl⟩
  exact (entry_stable member).1

private theorem index_bound {es : List Entry} {n : Nat} (hit : atIndex es n = some e) :
    n < es.length := by
  induction es generalizing n with
  | nil => cases hit
  | cons x xs ih =>
    cases n with
    | zero => exact Nat.zero_lt_succ _
    | succ n => exact Nat.succ_lt_succ (ih hit)

theorem slot_lt (member : e ∈ entries) : e.slot < entries.length :=
  index_bound (entry_stable member).2

theorem address_unique (a : e ∈ entries) (b : f ∈ entries) (eq : e.slot = f.slot) : e = f := by
  have addr := (entry_stable a).2
  rw [eq] at addr
  exact Option.some.inj (addr.symm.trans (entry_stable b).2)

theorem resolved_method (found : resolve site key = some e) :
    methodAt e.slot = some e := (entry_stable (resolve_sound found).1).2

private theorem collect_mem {xs : List Entry} (mem : e ∈ xs) (data : e.data = true) :
    e.method ∈ collect xs := by
  induction mem with
  | head => rw [collect,ite_eq_left data];exact .head _
  | tail x _ ih =>
    rw [collect]
    split
    · exact .tail _ ih
    · exact ih

theorem table_member (found : resolve site key = some e) (data : e.data = true) :
    e.method ∈ table :=
  collect_mem (resolve_sound found).1 data

theorem non_constructor (e : Entry) :
    ¬ Constructors.Constructible (.method e.method) :=
  Constructors.method_not_constructor e.method

end JsProof.Test262.TypedArrayBrands
