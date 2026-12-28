import ObjectPrimitivePutLaws
import Test262TemplateTailNumber

/-!
Two disjoint projections of primitive prototypes. Frame 5 stores the caller's trap counters and frame 11 is the foreign global. A Symbol created before an indirect eval has a different origin from one evaluated inside it. ToObject always uses the current executing realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferencePrimitive
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor ObjectId Outcome Key)
open Objects
open Values (Number Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AnnexProperty (allowed permit)
open Compound.ArithmeticNumber (sum)

inductive Family where
  | number | string | boolean | symbol
  deriving Repr, DecidableEq, Lean.ToExpr

def families := [Family.number,.string,.boolean,.symbol]

def Family.index : Family → Nat
  | .number => 1
  | .string => 2
  | .boolean => 3
  | .symbol => 4

def Family.name : Family → String
  | .number => "Number"
  | .string => "String"
  | .boolean => "Boolean"
  | .symbol => "Symbol"

def Family.counter : Family → String
  | .number => "numberCount"
  | .string => "stringCount"
  | .boolean => "booleanCount"
  | .symbol => "symbolCount"

def Family.base (writing remote : Bool) : Family → V
  | .number => num (if writing then 0 else 1)
  | .string => .primitive (.text [])
  | .boolean => .primitive (.flag true)
  | .symbol => .symbol (if writing && remote then 2 else 1)

def Family.ofValue : V → Option Family
  | .primitive (.number _) => some .number
  | .primitive (.text _) => some .string
  | .primitive (.flag _) => some .boolean
  | .symbol _ => some .symbol
  | _ => none

def root (remote : Bool) := if remote then 6 else 0
def proto (remote : Bool) (f : Family) := root remote + f.index
def globalId (remote : Bool) := root remote + 5
def targetKey := key "test262"
def rhs : V := .primitive .null

structure Register where
  kind : Family
  target : ObjectId
  setter : ObjectId
  handler : ObjectId
  proxy : ObjectId
  deriving Repr, DecidableEq

structure Event where
  installed : Register
  key : Key
  value : V
  receiver : V
  deriving Repr, DecidableEq

structure Memory where
  links : List Register := []
  boxes : List (ObjectId × V) := []
  events : List Event := []
  deriving Repr, DecidableEq

abbrev Heap := Objects.Heap Memory
def inert : Objects.Calls Memory := fun _ _ _ h => (.typeError,h)

def realm (remote : Bool) : Boxing.Realm Memory where
  objectPrototype := root remote
  wrapperPrototype v := (Family.ofValue v).map (proto remote)
  remember m id v := {m with boxes := (id,v)::m.boxes}

def plain (remote : Bool) : Object := {prototype := some (root remote)}
def global : Object :=
  {prototype := some 0,properties := (key "spy",.data .undef true true false)::families.map
    (fun f => (key f.counter,.data (num 0) true true false))}

def initial (writing : Bool) : Heap :=
  let a := plain false
  let b := plain true
  ⟨[{},a,{a with properties := [(Objects.Assign.lengthKey,.data (num 0) false false false)]},
    a,a,if writing then global else a,
    {},b,{b with properties := [(Objects.Assign.lengthKey,.data (num 0) false false false)]},
    b,b,b,a],{}⟩

def ops (remote : Bool) : Invocation.Operations Memory where
  realm := realm remote
  get h i k receiver := Objects.get inert h i k receiver h.nodes.length
  callable _ _ := false
  call _ _ _ _ := none

theorem distinct (x y : Family) : proto false x ≠ proto true y := by
  cases x <;> cases y <;> decide

theorem baseFamily (writing remote : Bool) (f : Family) :
    Family.ofValue (Family.base writing remote f) = some f ∧
    (realm remote).wrapperPrototype (Family.base writing remote f) = some (proto remote f) ∧
    Boxing.Boxable (Family.base writing remote f) := by
  cases f <;> exact ⟨rfl,rfl,by first | exact True.intro | exact ⟨Nat.zero_le _,rfl⟩⟩

theorem fresh (writing remote : Bool) (f : Family) (h : Heap) :
    let v := Family.base writing remote f
    ∃ i o t, Lineage.coerce (realm remote) h v = some (.normal i,t) ∧
      Boxing.New h o i t ∧ o.prototype = some (proto remote f) ∧
      t.extra = {h.extra with boxes := (i,v)::h.extra.boxes} := by
  let v := Family.base writing remote f
  have prim := baseFamily writing remote f
  obtain ⟨o,i,t,wrap,run,made,stored⟩ :=
    Boxing.wrapped (realm remote) h prim.2.2 (mode := .valueOf) trivial
  exact ⟨i,o,t,by rw [Lineage.coerce,run];rfl,made,
    (Lineage.boxed_prototype _ wrap).trans prim.2.1,stored⟩

theorem receiver (ops : Invocation.Operations Memory) {h : Heap} {v k x t}
    (ok : Invocation.getV ops h v k = some (.normal x,t)) :
    ∃ i u, Lineage.coerce ops.realm h v = some (.normal i,u) ∧
      ops.get u i k v = some (.normal x,t) := by
  cases Invocation.getV_iff.mp ok with
  | property wrapped got => exact ⟨_,_,wrapped,got⟩

end JsProof.Test262.ReferencePrimitive
