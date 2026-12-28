import Test262ChainCall
import Test262RegExpParse

/-!
Exercise the dynamic exec lookup and the original matcher receiver. A fresh projection of the pristine RegExp intrinsics is introduced at the first and only use. Primitive String and Number coercions require no user callbacks. No conversion of a different type is assumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainMember
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (Ops Place Link Action load step perform run Runs run_iff)
open ObjectBox (Brand)
open ChainCall (Memory Store)

namespace Range
open Objects (Get)
open Objects.RegExpCore (Code)
open Objects.Outcome (after)
open RegExpSyntax (Literal)

structure Frame where
  testId : ObjectId
  execId : ObjectId
  proto : ObjectId
  id : ObjectId
  code : Code

def methods (test exec : ObjectId) : Object :=
  {prototype := some Brand.ordinary.prototype, properties := [
    GeneratorMeta.hidden "test" (.object test) true,GeneratorMeta.hidden "exec" (.object exec) true]}

def literal (p : ObjectId) : Object :=
  {prototype := some p,properties := [(key "lastIndex",.data (num 0) true false false)]}

def make (s : Literal) (h : Store) : Frame × Store :=
  let (i,t) := h.allocate (GeneratorMeta.fn Brand.function.prototype "test" 1)
  let (j,u) := t.allocate (GeneratorMeta.fn Brand.function.prototype "exec" 1)
  let (p,w) := u.allocate (methods i j)
  let (x,z) := w.allocate (literal p)
  (⟨i,j,p,x,s.code⟩,z)

structure Ready (c : Frame) (h : Store) : Prop where
  self : h.node c.id = some (literal c.proto)
  prototype : h.node c.proto = some (methods c.testId c.execId)

theorem entered (s : Literal) (h : Store) :
    let (c,t) := make s h
    Ready c t ∧ c.code = s.code ∧ t.extra = h.extra ∧
      ∀ j o, h.node j = some o → t.node j = some o := by
  let i := h.nodes.length
  let u := h.allocate (GeneratorMeta.fn Brand.function.prototype "test" 1)
  let v := u.2.allocate (GeneratorMeta.fn Brand.function.prototype "exec" 1)
  let w := v.2.allocate (methods i v.1)
  have atPrototype := v.2.node_allocate (methods i v.1)
  exact ⟨⟨w.2.node_allocate (literal w.1),Heap.allocate_preserves atPrototype (literal w.1)⟩,
    rfl,rfl,fun _ _ prior => Heap.allocate_preserves (Heap.allocate_preserves
      (Heap.allocate_preserves (Heap.allocate_preserves prior
        (GeneratorMeta.fn Brand.function.prototype "test" 1))
        (GeneratorMeta.fn Brand.function.prototype "exec" 1))
      (methods i v.1)) (literal w.1)⟩

theorem Ready.read {c h} (ok : Ready c h) (call : Objects.Calls Memory) :
    Get call h c.id (key "test") (.object c.id) 3 (.normal (.object c.testId),h) ∧
    Get call h c.id (key "exec") (.object c.id) 3 (.normal (.object c.execId),h) ∧
    Get call h c.id (key "lastIndex") (.object c.id) 3 (.normal (num 0),h) := by
  exact ⟨⟨some ⟨c.proto,.data (.object c.testId) true false true⟩,
      .parent ok.self rfl rfl (.own ok.prototype rfl),.data⟩,
    ⟨some ⟨c.proto,.data (.object c.execId) true false true⟩,
      .parent ok.self rfl rfl (.own ok.prototype rfl),.data⟩,
    ⟨some ⟨c.id,.data (num 0) true false false⟩,.own ok.self rfl,.data⟩⟩

def deny : Objects.Calls Memory := fun _ _ _ h => (.typeError,h)

def primitive : Objects.Strings.Ops Memory where
  codec := ⟨fun _ => none,fun _ => none,fun _ => none⟩
  conversion := ⟨fun _ _ _ => none,fun _ _ => false,fun _ _ _ _ => none⟩
  toPrimitive := 0
  isRegExp := fun _ _ => none

def backend : Objects.RegExpUnit.Ops Memory :=
  ⟨primitive,deny,deny,3,Brand.array.prototype⟩

def Frame.slot (c : Frame) (x : ObjectId) : Option Code :=
  if x = c.id then some c.code else none

theorem Frame.branded (c : Frame) : c.slot c.id = some c.code := by
  rw [slot,ite_eq_left rfl]

def Frame.library (c : Frame) := Objects.RegExpCore.dispatch backend c.slot c.execId

def call (c : Frame) (h : Store) (arg : V) :=
  after (Objects.RegExpUnit.test c.library h (.object c.id) arg)
    fun b t => some (.normal (flag b),t)

def dispatch (c : Frame) (h : Store) (fn receiver : V) (args : List V) : Option (Outcome Memory V) := do
  guard (fn = .object c.testId ∧ receiver = .object c.id)
  let [v] := args | none
  call c h v

def ops (c : Frame) : Ops Memory V Text where
  read h base raw receiver := do
    let .object i := base | none
    let k ← ChainFlow.keyOf raw
    Objects.get deny h i k receiver 3
  index h v := some (.normal v,h)
  arguments h s := some (.normal [.primitive (.text s)],h)
  invoke := dispatch c

def links (arg : Text) : List (Link V Text) :=
  [.next true (.index (str "test")),.next false (.apply arg)]

theorem Ready.via_exec {c h} (ok : Ready c h) {s : Text} (valid : Text.Representable s) :
    Objects.RegExpUnit.test c.library h (.object c.id) (.primitive (.text s)) =
      after (Objects.RegExpCore.exec backend c.slot h (.object c.id) (.primitive (.text s)))
        fun matchId t => some (.normal matchId.isSome,t) := by
  exact Objects.RegExpCore.test_agrees (fn := c.execId) valid c.branded (ok.read deny).2.1

theorem Ready.via_chain {c h} (ok : Ready c h) (arg : Text) :
    run (ops c) h (.value (.object c.id)) (links arg) = call c h (.primitive (.text arg)) := by
  have hit : (ops c).read h (.object c.id) (str "test") (.object c.id) =
      some (.normal (.object c.testId),h) := Objects.get_iff.mp (ok.read deny).1
  change run (ops c) h (.property (.object c.id) (str "test") (.object c.id))
      [.next false (.apply arg)] = _
  rw [ChainFlow.call_receiver (a := arg) (args := [.primitive (.text arg)]) (u := h) hit rfl rfl]
  dsimp only [ops]
  rw [dispatch,permit ⟨rfl,rfl⟩]
  rfl

def test (h : Store) (arg : Text) : Option (Outcome Memory V) := do
  let r ← RegExpSyntax.literal "/[a-z]/"
  let (c,t) := make r h
  run (ops c) t (.value (.object c.id)) (links arg)

theorem observed {h arg out} (ran : test h arg = some out) :
    ∃ r c t, RegExpSyntax.literal "/[a-z]/" = some r ∧ make r h = (c,t) ∧
      Ready c t ∧ c.code = r.code ∧
      Runs (ops c) t (.value (.object c.id)) (links arg) out ∧
      call c t (.primitive (.text arg)) = some out := by
  obtain ⟨r,lit,ok⟩ := unpack ran
  have ready := entered r h
  exact ⟨r,_,_,lit,rfl,ready.1,ready.2.1,run_iff.mp ok,(ready.1.via_chain arg).symm.trans ok⟩

end Range

end JsProof.Test262.ChainMember
