import Test262SmSuperPrimitiveRead

/-!
Two default constructors, one getter and two methods. Repeated construction leaves both prototype levels and the intrinsic call method intact. A single fresh Symbol is bound outside the calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperPrimitive
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration

open SmSuperHome (start putMethod Creates creates caller plan)

def prop := key "prop_this"
def acc := Descriptor.accessor (some 13) none false true
def root := (TargetSuper.proto (some 0) 12).put prop acc
def parent (p : Program) := TargetSuper.fresh TargetSuper.origin p.parent 0 start
def base (p : Program) := stack start
  [root,TargetSuper.constructor p.parent 0 1 11,fn 1 "get prop_this" 0]
def h0 := TargetSuper.proto (some 11) 15
def h1 := putMethod h0 "super_prop" 16
def home := putMethod h1 "super_elem" 17
def layout (p : Program) (obj : Object) (fs : List Object) :=
  stack (base p) ([obj,TargetSuper.constructor p.child 0 12 14] ++ fs)
def m (e : Bool) := fn 1 (name e) 0
def idOf (e : Bool) : Nat := if e then 17 else 16
def selected (p : Program) := layout p h0 []
def named (p : Program) := layout p h1 [m false]
def ready (p : Program) := layout p home [m false,m true]

def cell (p : Program) := Symbols.Cell.localId 0 (some p.description)
def pool (p : Program) := (Symbols.reserve (cell p) []).2
def symbol (p : Program) := (Symbols.reserve (cell p) []).1

structure Built (p : Program) : Prop where
  getter : ClassDefinition.Defined ((parent p).allocate (fn 1 "get prop_this" 0)).2
    11 prop acc (base p)
  heritage : TargetSuper.extendsFrom (base p) 12 11
  defined : SmSuperSpread.Defined 12 (base p) p.child 0 (selected p)
  first : Creates (selected p) 14 h0 "super_prop" 0 (named p)
  second : Creates (named p) 14 h1 "super_elem" 0 (ready p)
  fresh : Symbols.find (cell p) [] = none
  localSymbol : Symbols.find (cell p) (pool p) = some (symbol p)
  distinct : ∀ k : Symbols.Constant, k.id < symbol p

theorem built (p : Program) : Built p :=
  ⟨ClassDefinition.install_iff.mp rfl,TargetSuper.heritage rfl,⟨rfl,rfl⟩,
    creates rfl rfl rfl rfl,creates rfl rfl rfl rfl,rfl,Symbols.reserved _ _,Symbols.below⟩

structure Stable (p : Program) (h : Store) : Prop where
  intrinsic : h.node 1 = some caller
  getter : h.node 11 = some root
  proto : h.node 14 = some home
  ctor : h.node 15 = some (TargetSuper.constructor p.child 0 12 14)
  methods : ∀ e, h.node (idOf e) = some (m e)

variable {p : Program} {h : Store}

theorem stable (p : Program) : Stable p (ready p) :=
  ⟨rfl,rfl,rfl,rfl,by intro e;cases e <;> rfl⟩

abbrev step (h : Store) := enter h 14

theorem Stable.keep (s : Stable p h) : Stable p (step h) :=
  ⟨Heap.allocate_preserves s.intrinsic _,Heap.allocate_preserves s.getter _,
    Heap.allocate_preserves s.proto _,Heap.allocate_preserves s.ctor _,
    fun e => Heap.allocate_preserves (s.methods e) _⟩

def Constructed (h : Store) :=
  SmSuperDispatch.Invoked (plan 12 15) .implicit [] 15 ⟨h,none⟩
    (.normal h.nodes.length,⟨step h,none⟩)

theorem Stable.construct (s : Stable p h) : Constructed h := by
  have selected : SmSuperDispatch.Resolves (plan 12 15) ⟨h,none⟩ 12 true :=
    ⟨_,s.ctor,rfl,rfl⟩
  have hit : Get deny h 15 (key "prototype") (.object 15) h.nodes.length
      (.normal (.object 14),h) :=
    ⟨_,Search.mono (.own (n:=0) s.ctor rfl)
      (Nat.lt_of_le_of_lt (Nat.zero_le _) (Heap.node_lt s.ctor)),.data⟩
  refine SmSuperDispatch.forwards selected ?_ .implicit
  change TargetSuper.build TargetSuper.noBody h 12 [] 15 = _
  unfold TargetSuper.build FunctionNew.Base.construct
  rw [get_iff.mp hit]
  rfl

end JsProof.Test262.SmSuperPrimitive
