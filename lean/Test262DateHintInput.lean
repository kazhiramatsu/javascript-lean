import Test262DateHintRealm
import ObjectDateHint
import ObjectStringCreationBox

/-!
Invalid hints can themselves be objects. Constructing a String wrapper
allocates its immutable indices and length. A literal containing a
function expression allocates that function without executing its body.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateHintReject
open Objects Objects.Dates
open Values (Text Datum)
open GeneratorMeta (V key)
open DateHintRealm (realm)

abbrev W := World Unit

def ctor := DateHintRealm.fn.put (key "prototype") (.data (.object 12) false false false)
def initial : W := DateHintRealm.world () [ctor,{prototype := some realm.objectProto}]

structure Live (w : W) : Prop where
  ready : DateHintRealm.Ready w
  stringCtor : w.heap.node 11 = some ctor

theorem initial_live : Live initial := ⟨DateHintRealm.ready _ _,rfl⟩

theorem Live.keep {w t} (h : Live w) (ext : w.extendsHeap t) : Live t :=
  ⟨h.ready.keep ext,(ext.2 _ _ h.stringCtor).1⟩

def strings : Strings.Creation.Realm Unit where
  ops := ⟨⟨fun _ => none,fun _ => none,fun _ => none⟩,
    ⟨fun _ _ _ => none,fun _ _ => false,fun _ _ _ _ => none⟩,0,fun _ _ => none⟩
  getter := fun _ _ _ h => (.typeError,h)
  keys := ⟨key "prototype",key "constructor"⟩
  ctor := 11
  remember := fun a _ _ => a

def wrap (s : Text) := Assign.wrapper (fun _ => some 12) (.primitive (.text s))

theorem boxes {w : W} {s o} (live : Live w) (made : wrap s = some o) :
    Strings.Creation.Boxed strings w.heap s w.heap.nodes.length (w.push o none).heap := by
  have get : Strings.Factory.read strings.getter strings.keys w.heap strings.ctor =
      some (12,w.heap) := Strings.Factory.read_iff.mpr
    ⟨_,Search.own live.stringCtor (Object.own_put _ _ _),.data⟩
  have fresh : Assign.freshBox (fun _ => some 12) strings.remember w.heap
      (.primitive (.text s)) = some (.normal w.heap.nodes.length,(w.push o none).heap) := by
    unfold wrap at made
    rw [Assign.freshBox,made]
    rfl
  have created : Strings.Creation.box strings w.heap s =
      some (.normal (.object w.heap.nodes.length),(w.push o none).heap) :=
    Assign.bind_some_iff.mpr ⟨_,get,Assign.bind_some_iff.mpr ⟨_,fresh,rfl⟩⟩
  obtain ⟨_,_,eq,result⟩ := Strings.Creation.boxed created
  cases eq
  exact result

inductive Hint where
  | missing
  | literal (x : Datum)
  | boxed (s : Text)
  | literalObject (body : Text)
  deriving Lean.ToExpr

def object (i : ObjectId) := ({prototype := some realm.objectProto} : Object).put
  (key "toString") (.data (.object i) true true true)

inductive Argument (w : W) : Hint → V → W → Prop where
  | missing : Argument w .missing (.primitive .undef) w
  | literal : Argument w (.literal x) (.primitive x) w
  | boxed : Strings.Creation.Boxed strings w.heap s i u.heap →
      Argument w (.boxed s) (.object i) u
  | literalObject : w.heap.node i = none → u.heap.node i = some (object j) →
      u.heap.node j = some DateHintRealm.fn →
      i ≠ j → Argument w (.literalObject body) (.object i) u

def invalid : Hint → Bool
  | .missing | .literalObject _ => true
  | .literal x => (ToPrimitive.preference (.primitive x)).isNone
  | .boxed s => (wrap s).isSome

theorem evaluated {w : W} {a} (live : Live w) (ok : invalid a = true) :
    ∃ v u, Argument w a v u ∧ w.extendsHeap u ∧ ToPrimitive.preference v = none := by
  cases a with
  | missing => exact ⟨_,_,.missing,w.refl,rfl⟩
  | literal x =>
    change (ToPrimitive.preference (.primitive x)).isNone = true at ok
    cases h : ToPrimitive.preference (.primitive x) with
    | some => rw [h] at ok; cases ok
    | none => exact ⟨_,_,.literal,w.refl,h⟩
  | boxed s =>
    change (wrap s).isSome = true at ok
    cases hit : wrap s with
    | none => rw [hit] at ok; cases ok
    | some o => exact ⟨_,_,.boxed (boxes live hit),(w.pushed o none).2.2.2,rfl⟩
  | literalObject body =>
    let o := object (w.heap.nodes.length+1)
    let t := w.push o none
    let u := t.push DateHintRealm.fn none
    obtain ⟨unused,present,_,ext⟩ := w.pushed o none
    obtain ⟨_,fn,_,more⟩ := t.pushed DateHintRealm.fn none
    have n : t.heap.nodes.length = w.heap.nodes.length + 1 := by
      change (w.heap.nodes ++ [o]).length = _
      rw [List.length_append]
      rfl
    rw [n] at fn
    exact ⟨_,u,.literalObject unused (more.2 _ _ present).1 fn
      (Nat.ne_of_lt (Nat.lt_succ_self _)),World.append ext more,rfl⟩

end JsProof.Test262.DateHintReject
