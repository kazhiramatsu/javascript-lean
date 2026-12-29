import Test262DateJSONRealm
import Test262DateBrandCalls
import ObjectStringCreationBox

/-!
The prototype object has methods but has no date value of its own.
Adding setFullYear below preserves each other slot. A named String
wrapper, when present, receives its own immutable index descriptors.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateNoSlot
open Objects Objects.Dates
open GeneratorMeta (V key)
open IntrinsicOwn (Reads HasSlot)
open DateHintRealm (fn)

abbrev W := World Nat

inductive Method where
  | time
  | year
  | iso
  | text
  deriving Lean.ToExpr

def Method.name : Method → String
  | .time => "getTime"
  | .year => "setFullYear"
  | .iso => "toISOString"
  | .text => "toString"

def Method.id : Method → ObjectId
  | .time => 2
  | .year => 20
  | .iso => 17
  | .text => 19

def realm := {DateJSONRealm.realm with
  calls := fun i => DateJSONRealm.realm.calls i || i == 20 || i == 21}
def proto := DateJSONRealm.put DateJSONRealm.proto "setFullYear" 20
def ctor := fn.put (key "prototype") (.data (.object 22) false false false)

def initial : W :=
  let w := DateJSONRealm.world 0 [fn,ctor,{prototype := some 7}]
  {w with heap := w.heap.setNode 1 proto}

structure Ready (w : W) : Prop where
  live : DateRealm.Live realm .getTime w
  protoNode : w.heap.node 1 = some proto
  method : ∀ m : Method, w.heap.node m.id = some fn

theorem ready : Ready initial := by
  refine ⟨⟨⟨DateHintRealm.owner,rfl,Object.own_put _ _ _⟩,⟨proto,rfl,rfl⟩,
    ⟨fn,rfl,rfl,rfl⟩,⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl,rfl,rfl,
    ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,rfl⟩,rfl,?_⟩
  intro m; cases m <;> rfl

theorem Ready.keep {w t} (alive : Ready w) (ext : w.extendsHeap t) : Ready t :=
  ⟨alive.live.preserved ext,(ext.2 _ _ alive.protoNode).1,fun m =>
    (ext.2 _ _ (alive.method m)).1⟩

def Resolved (w : W) (m : Method) :=
  Reads w.heap 0 (key "prototype") (.object 1) ∧
  Reads w.heap 1 (key m.name) (.object m.id) ∧ realm.calls m.id = true ∧
  realm.calls 4 = true ∧ ∀ call, Get call w.heap m.id (key "call") (.object m.id) 2
    (.normal (.object 4),w.heap)

theorem Ready.resolves {w} (h : Ready w) (m : Method) : Resolved w m := by
  obtain ⟨_,node,own⟩ := h.live.inherited
  have slot : proto.own (key m.name) = some (.data (.object m.id) true false true) := by
    cases m <;> rfl
  exact ⟨HasSlot.read h.live.ctor,IntrinsicOwn.reads h.protoNode slot,
    by cases m <;> rfl,rfl,
    fun _ => ⟨_,Search.parent (h.method m) rfl rfl (.own node own),.data⟩⟩

def strings : Strings.Creation.Realm Nat where
  ops := ⟨⟨fun _ => none,fun _ => none,fun _ => none⟩,
    ⟨fun _ _ _ => none,fun _ _ => false,fun _ _ _ _ => none⟩,0,fun _ _ => none⟩
  getter := fun _ _ _ h => (.typeError,h)
  keys := ⟨key "prototype",key "constructor"⟩
  ctor := 21
  remember := fun a _ _ => a

def wrap (s : Values.Text) := Assign.wrapper (fun _ => some 22) (.primitive (.text s))

inductive Prepared : Option Values.Text → V → W → Prop where
  | direct : Prepared none (.object 1) initial
  | boxed : Strings.Creation.Boxed strings initial.heap s i t.heap →
      Prepared (some s) (.object i) t

def supported : Option Values.Text → Bool
  | none => true
  | some s => (wrap s).isSome

theorem prepared {a} (ok : supported a = true) :
    ∃ v t, Prepared a v t ∧ Ready t ∧ DateBrand.Bare t v ∧ initial.extendsHeap t := by
  cases a with
  | none => exact ⟨_,_,.direct,ready,.plain ready.protoNode ready.live.bare,initial.refl⟩
  | some s =>
    change (wrap s).isSome = true at ok
    cases hit : wrap s with
    | none => rw [hit] at ok; cases ok
    | some o =>
      have made : Assign.freshBox (fun _ => some 22) strings.remember initial.heap
          (.primitive (.text s)) = some (.normal initial.heap.nodes.length,
            (initial.push o none).heap) := by
        unfold wrap at hit
        rw [Assign.freshBox,hit]; rfl
      have created : Strings.Creation.box strings initial.heap s =
          some (.normal (.object initial.heap.nodes.length),(initial.push o none).heap) :=
        Assign.bind_some_iff.mpr ⟨_,made,rfl⟩
      obtain ⟨_,_,eq,proof⟩ := Strings.Creation.boxed created
      cases eq
      obtain ⟨_,node,slot,pres⟩ := initial.pushed o none
      exact ⟨_,_,.boxed proof,ready.keep pres,.plain node slot,pres⟩

end JsProof.Test262.DateNoSlot
