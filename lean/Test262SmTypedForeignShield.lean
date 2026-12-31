import Test262SmTypedForeignRealm
import ObjectBufferBuild
import ObjectDefineProperty

/-!
The actual descriptor conversion installs a nonconfigurable getter on the donor buffer. The local result uses the caller's native ArrayBuffer even for the empty foreign shared view. A direct access to the donor would throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedForeign
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V key str flag num unpack repack guarded ascii)
open TypedArrays (Witness Element)
open TypedArrays.Species (big)
open TypedArrays.Construction (Initialized)
open TypedArrays.Copy (Path geometry target)
open TypedArrays.Transfer (Copied lane)
open TypedCtorCopy (destination readAt Converted)
open TypedArrayIndex (Filled region converted exactCell Snapshot)
open TypedArrayResize (format)
open ByteConversions (atIndex)
open DataViews (Bytes)
open SmTypedShell (Ctor roster Group)
open FunctionNew (Store deny)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open SmSuperSpread (number)


open GeneratorMeta (fn hidden)
open SpeciesConstructor (ctorKey)
open TypedCtorCopy (base buffer)
open SmTypedClone (Shape Born Here)
open Objects.Properties (defineProperty)

def sharedRequest : Buffers.Build.Request :=
  {shared:=true,length:=.primitive (.number .posZero)}

theorem shared_buffer : ∃ t,
    Buffers.Build.Created Buffers.Build.bounded sharedRequest
      (.ok ⟨16,4,.shared 0 none⟩,t) := by
  have snapshot : (Buffers.Build.create Buffers.Build.bounded sharedRequest).map Prod.fst =
      some (.ok ⟨16,4,.shared 0 none⟩) := rfl
  cases step : Buffers.Build.create Buffers.Build.bounded sharedRequest with
  | none => rw [step] at snapshot; cases snapshot
  | some pair =>
    obtain ⟨result,t⟩ := pair
    rw [step] at snapshot
    cases snapshot
    exact ⟨t,Buffers.Build.create_iff.mp step⟩

def slots : Kind → Buffers.Slots
  | .direct => .array 0 none
  | .shared => .shared 0 none

theorem allocation (k : Kind) :
    Buffers.Slots.create k.source.shared 0 none = some (slots k) ∧
    Buffers.Slots.create false 0 none = some (.array 0 none) := by
  cases k <;> exact ⟨rfl,rfl⟩

-- The caller's ArrayBuffer.prototype is at 1. The two foreign buffer
-- prototypes are distinct from it and from one another.
def Kind.parent : Kind → Nat
  | .direct => 7
  | .shared => 8

def donor (k : Kind) : Objects.Object := {prototype:=some k.parent}

def initial (k : Kind) : Store :=
  ⟨[donor k,base,{prototype:=some 3,properties:=[(key "get",.fresh (.object 5))]},
    {},fn 3 "ArrayBuffer" 1,fn 3 "get" 0,{}, {}, {}],()⟩

def locked (k : Kind) := (donor k).put ctorKey (.accessor (some 5) none false false)
def ready (k : Kind) := (initial k).setNode 0 (locked k)

def ops : Objects.Properties.Hooks Unit := ⟨deny,fun _ i => decide (i = 5)⟩

structure Installed (k : Kind) : Prop where
  different : k.parent ≠ 1
  set : defineProperty .object ops (initial k) 3 (.object 0) ctorKey (.object 2) =
    some (.normal (.object 0),ready k)
  after : (ready k).node 0 = some (locked k)
  here : Here (ready k)

theorem setup (k : Kind) : Installed k := by
  cases k <;> exact ⟨by decide,rfl,rfl,rfl⟩

def call (message : Text) : Calls Unit := fun i receiver args h =>
  if i = 5 ∧ receiver = .object 0 ∧ args = [] then
    let (j,t) := h.allocate (SmTypedClone.thrown message)
    (.throwValue (.object j),t)
  else (.typeError,h)

def Rejects (h : Store) (message : Text) :=
  Get (call message) h 0 ctorKey (.object 0) 1
    (.throwValue (.object h.nodes.length),(h.allocate (SmTypedClone.thrown message)).2)

theorem rejects {h : Store} {k : Kind} (present : h.node 0 = some (locked k)) (message : Text) :
    Rejects h message := by
  have raises : call message 5 (.object 0) [] h =
      (.throwValue (.object h.nodes.length),(h.allocate (SmTypedClone.thrown message)).2) := rfl
  exact ⟨_,.own present rfl,raises ▸ Objects.Read.getter (g:=5) (e:=false) (c:=false)⟩

theorem own (k : Kind) :
    ∃ d t before after,
      Objects.Properties.toDescriptor ops (initial k) 3 (.object 2) =
        some (.normal d,t) ∧ d.valid = true ∧ (t : Store).node 0 = some before ∧
      Objects.Properties.Applied before ctorKey d after ∧ (ready k).node 0 = some after ∧
      ready k = t.setNode 0 after :=
  Objects.Properties.successful_definition (setup k).set

structure Copy (k : Kind) (n : Nat) (c : Ctor) (h t : Store) : Prop where
  ordinal : n = h.nodes.length
  concrete : SmTypedShell.Bound c
  shape : Shape (foreign k) c.element 0
  fresh : Born (foreign k) c.element h t
  ordinary : Buffers.Slots.create false (target c.element 0 destination).byteLength none =
    some (.array 0 none)
  noInherited : (foreign k).view.buffer ≠ (target c.element 0 destination).view.buffer
  distinct : TypedArrayIndexRealm.ctor .other .int32 ≠ TypedArrayIndexRealm.ctor .caller c.element
  route : ∀ le (mem : Bytes), ∃ t, SmTypedClone.BytesPost (foreign k) c.element [] le mem t ∧
    TypedCtorCopy.Visible .int32 c.element 0 le t

theorem once {k c} (hit : c ∈ roster .native) {h : Store} (here : Here h) :
    Copy k h.nodes.length c h (h.allocate buffer).2 := by
  have made := copied k hit
  refine ⟨rfl,SmTypedShell.bound c,made,SmTypedClone.born made here,?_,Ne.symm made.buffer,
    (cross k hit).1,?_⟩
  · rw [made.width,Nat.zero_mul]
    rfl
  intro le mem
  have empty : SmTypedClone.Holds (foreign k) le mem 0 [] := by
    intro _ _ bad; cases bad
  obtain ⟨t,post⟩ := SmTypedClone.bytes (xs:=[]) made.initialized (Ne.symm made.buffer)
    empty ⟨rfl,fun _ bad => nomatch bad⟩
  exact ⟨t,post,TypedCtorCopy.visible _ _ _ _ _⟩

end JsProof.Test262.SmTypedForeign
