import JSourceCreationKeys
import JPreservationWithConstruct

/-! The two fresh addresses and the five sequential DefineOwnProperty
actions. The ordinary payload and the captured slot table are tracked
separately for the same function. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Creation

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal six false_bit bit_out atom_clean text_clean arguments spelling)
open WithStmt (pointer pointer_clean)
open Objects (Object Descriptor)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post next final : St} {cx : Ctx}
  {scope : Local.Path} {fn : E .t_object_loc} {recvArg : E .t_value} {source : E .t_string}
  {vs : List Flow.Val} {cmds : List Param.Command} {n i : Nat}
  {e : Expression} {out : E .t_out} {s t x y k m label : T}
  {o : Object} {d : Descriptor} {w : Values.Text}

def methods (scope : Local.Path) (cmds : List Param.Command) (source : E .t_string) :=
  (Binding.closure scope cmds source).val.atN 2

def protoLabel := units [79,98,106,101,99,116]
def sized := Binding.shape.put (.string StringBox.name) arity
def linked (n : Nat) := sized.put (.string prototypeKey) (link (n+1) false)
def restricted (n : Nat) := (linked n).put (.string ArgObject.caller) Accessor.restricted
def complete (n : Nat) := (restricted n).put (.string arguments) Accessor.restricted
def prototype (n : Nat) := ArgObject.blank.put (.string constructorKey) (link n true)

theorem record_eq (placed : Binding.Placed st scope cmds source n mid) :
    (Binding.closure scope cmds source).val =
      record Binding.shape (text "Function") (methods scope cmds source) := by
  obtain ⟨_,spelling⟩ := placed.spelling
  obtain ⟨m,eq,_⟩ := (Binding.resident placed.state placed.chain spelling cmds).content
  unfold methods Binding.closure
  rw [eq]
  rfl

theorem loaded (placed : Binding.Placed st scope cmds source n mid) :
    Resident mid n Binding.shape (text "Function") (methods scope cmds source) := by
  obtain ⟨_,spelling⟩ := placed.spelling
  refine resident placed.state_ok ?_
    (defaults cmds (placed.chain.clean placed.state) (spelling.symm ▸ text_clean _)) rfl
  rw [placed.result]
  exact (placed.counter.object_alloc _).2.2.1.trans (record_eq placed)

theorem ordinary (p : WithStmt.Prepared st.val n) :
    Resident p.store n ArgObject.blank protoLabel nilV :=
  resident p.final p.read ⟨rfl,rfl,rfl⟩ rfl

theorem distinct (n : Nat) : (pointer (n+1)).val ≠ (pointer n).val :=
  fun eq => Nat.succ_ne_self n (address_inj.mp eq)

theorem Resident.weaken (h : Resident st n o label m)
    (p : WithStmt.Prepared st.val (n+1)) : Resident p.store n o label m :=
  h.move p.final ((p.alloc.object_alloc WithStmt.shape).2.2.2.1 _ (Ne.symm (distinct n)))

structure Build (st : St) (scope : Local.Path) (cmds : List Param.Command)
    (source : E .t_string) (n : Nat) where
  base : St
  placed : Binding.Placed st scope cmds source n base
  measured : St
  length : Write base measured n StringBox.name arity
  prepare : WithStmt.Prepared measured.val (n+1)
  shell : St
  backref : Write prepare.store shell (n+1) constructorKey (link n true)
  attached : St
  attach : Write shell attached n prototypeKey (link (n+1) false)
  blocked : St
  blockCaller : Write attached blocked n ArgObject.caller Accessor.restricted
  result : St
  blockArguments : Write blocked result n arguments Accessor.restricted
  function : Resident result n (complete n) (text "Function") (methods scope cmds source)
  proto : Resident result (n+1) (prototype n) protoLabel nilV

theorem build (placed : Binding.Placed st scope cmds source n mid)
    (thrower : LiveAccessor st.val (some 73)) :
    ∃ b : Build st scope cmds source n, b.base = mid := by
  obtain ⟨measured,length,function⟩ :=
    (loaded placed).put (d := arity) StringBox.name_valid trivial rfl
  have p : WithStmt.Prepared measured.val (n+1) :=
    ⟨function.state,length.nextIndex placed.next⟩
  have here := function.weaken p
  have backOK : LiveDescriptor p.store.val (link n true) := here.live.linked
  obtain ⟨shell,backref,payload⟩ := (ordinary p).put constructor_ok backOK rfl
  have resident := here.move backref.frame.state
    (backref.frame.elsewhere _ (Ne.symm (distinct n)))
  have forwardOK : LiveDescriptor shell.val (link (n+1) false) := payload.live.linked
  obtain ⟨attached,attach,associated⟩ := resident.put prototype_ok forwardOK (by
    rw [Object.own_put_other _ (by decide +kernel)]
    rfl)
  have grows := (((placed.growth.trans length.frame.later).trans p.later).trans
    backref.frame.later).trans attach.frame.later
  have live := grows.accessor 73 thrower
  have deny : LiveDescriptor attached.val Accessor.restricted := ⟨live,live⟩
  obtain ⟨blocked,blockCaller,guarded⟩ := associated.put ArgObject.caller_ok deny (by
    rw [Object.own_put_other _ (by decide +kernel),Object.own_put_other _ (by decide +kernel)]
    rfl)
  have stays := blockCaller.frame.later.accessor 73 live
  have denyAgain : LiveDescriptor blocked.val Accessor.restricted := ⟨stays,stays⟩
  obtain ⟨result,blockArguments,done⟩ := guarded.put arguments_ok denyAgain (by
    rw [Object.own_put_other _ (by decide +kernel),Object.own_put_other _ (by decide +kernel),
      Object.own_put_other _ (by decide +kernel)]
    rfl)
  have edits := (attach.writes.trans blockCaller.writes).trans blockArguments.writes
  have proto := payload.move done.state (edits.elsewhere _ (distinct n))
  exact ⟨⟨mid,placed,measured,length,p,shell,backref,attached,attach,blocked,
    blockCaller,result,blockArguments,done,proto⟩,rfl⟩

end JsProof.JSCert.Source.Creation

#print axioms JsProof.JSCert.Source.Creation.record_eq
#print axioms JsProof.JSCert.Source.Creation.loaded
#print axioms JsProof.JSCert.Source.Creation.ordinary
#print axioms JsProof.JSCert.Source.Creation.distinct
#print axioms JsProof.JSCert.Source.Creation.Resident.weaken
#print axioms JsProof.JSCert.Source.Creation.build
