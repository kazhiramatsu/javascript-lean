import Test262AsyncClassAllRead
import Test262AsyncElementsCore

/-!
The two class layouts share lexical private slots, ordinary data fields
and synchronous method installation. In the generator class an accessor
returns a private method. In the method class an ordinary public async
function captures a private name and awaits the direct private call.
These are different descriptors. Within one layout all forwarders have
the same role, so the extra table contains exactly that kind of closure.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Test262.AsyncClassAll
open Values Objects Classes Classes.PrivateGenerator
open AsyncElements (bindSome guardSome)

def installPublic (owner : ObjectId) (w : World) (g : Getter) : Option World := do
  let k ← nameKey g.name
  let o ← w.heap.node owner
  guard (o.extensible && (o.own k).isNone)
  let (id,next) := w.heap.allocate {}
  let capture : Capture := ⟨owner,g.label⟩
  let getters := (id,capture) :: w.table.getters
  let holder := o.put k (.data (.object id) true false true)
  return ⟨{w.table with getters},next.setNode owner holder⟩

def installForwarder (kind : Flavor) (owner : ObjectId) : World → Getter → Option World :=
  match kind with
  | .method => installPublic owner
  | .generator => installGetter owner

def instantiate (kind : Flavor) (s : Subject) : Option World := do
  guard (s.members.valid && s.decl.checked)
  let fields ← Fields.resolveAll [] s.members.fields
  let (.normal (),h) ← Classes.declare (applyCode 1) empty s.decl | none
  let cls ← Classes.lookup s.cls h.extra.classes
  let methods ← installAll (installMethod cls.ctor) {heap := h} s.members.methods
  let forwarders ← installAll (installForwarder kind cls.ctor) methods s.members.getters
  let final ← Fields.instantiate [] s.cls forwarders.heap fields (some s.instanceName)
  return ⟨forwarders.table,final⟩

def Ready (kind : Flavor) (s : Subject) (w : World) : Prop :=
  s.members.valid = true ∧ s.decl.checked = true ∧
  ∃ fields h cls methods forwarders,
    Fields.Resolution [] s.members.fields fields ∧
    Classes.declare (applyCode 1) empty s.decl = some (.normal (),h) ∧
    Classes.lookup s.cls h.extra.classes = some cls ∧
    InstalledAll (installMethod cls.ctor) {heap := h} s.members.methods methods ∧
    InstalledAll (installForwarder kind cls.ctor) methods s.members.getters forwarders ∧
    Fields.Instantiated [] s.cls forwarders.heap fields (some s.instanceName) w.heap ∧
    w.table = forwarders.table

theorem ready {kind : Flavor} {s : Subject} {w : World} (ok : instantiate kind s = some w) :
    Ready kind s w := by
  unfold instantiate at ok
  obtain ⟨valid,ok⟩ := guardSome ok
  obtain ⟨fields,resolution,ok⟩ := bindSome ok
  obtain ⟨⟨c,h⟩,decl,ok⟩ := bindSome ok
  cases c with
  | typeError | throwValue => cases ok
  | normal u =>
    cases u
    obtain ⟨cls,ctor,ok⟩ := bindSome ok
    obtain ⟨methods,installed,ok⟩ := bindSome ok
    obtain ⟨forwarders,setup,ok⟩ := bindSome ok
    obtain ⟨final,created,ok⟩ := bindSome ok
    cases ok
    rw [Bool.and_eq_true] at valid
    obtain ⟨members,checked⟩ := valid
    exact ⟨members,checked,_,_,_,_,_,Fields.resolution resolution,decl,ctor,
      installed_all installed,installed_all setup,Fields.instantiated created,rfl⟩

def direct (w : World) (receiver : ObjectId) (name : String) : Option ObjectId := do
  let key ← nameKey name
  let o ← w.heap.node receiver
  let id ← AsyncElements.functionAt (o.own key)
  let capture ← Classes.lookup id w.table.getters
  let .method fn ← findSlot w.heap ⟨receiver,capture.owner,capture.label⟩ | none
  guard (Classes.lookup fn w.table.methods == some capture)
  return fn

def Direct (w : World) (receiver : ObjectId) (name : String) (fn : ObjectId) : Prop :=
  ∃ key id capture o, nameKey name = some key ∧ w.heap.node receiver = some o ∧
    o.own key = some (AsyncElements.methodSlot id) ∧
    (∀ call, Get call w.heap receiver key (.object receiver) 1 (.normal (.object id),w.heap)) ∧
    Classes.lookup id w.table.getters = some capture ∧ Classes.lookup fn w.table.methods = some capture ∧
    findSlot w.heap ⟨receiver,capture.owner,capture.label⟩ = some (.method fn)

theorem direct_sound {w receiver name fn} (ok : direct w receiver name = some fn) :
    Direct w receiver name fn := by
  unfold direct at ok
  obtain ⟨key,k,ok⟩ := bindSome ok
  obtain ⟨o,node,ok⟩ := bindSome ok
  obtain ⟨id,desc,ok⟩ := bindSome ok
  obtain ⟨capture,forwarder,ok⟩ := bindSome ok
  obtain ⟨slot,found,ok⟩ := bindSome ok
  cases slot with
  | method fn' =>
    obtain ⟨equal,done⟩ := guardSome ok
    have code : fn' = fn := Option.some.inj done
    subst fn'
    have own := AsyncElements.functionAt_slot desc
    exact ⟨key,id,capture,o,k,node,own,fun _ => ⟨_,.own node own,.data⟩,
      forwarder,beq_iff_eq.mp equal,found⟩
  | _ => cases ok

theorem Direct.brand {w receiver name fn} (ran : Direct w receiver name fn) :
    ∃ capture, Classes.lookup fn w.table.methods = some capture ∧
      findSlot w.heap ⟨receiver,capture.owner,capture.label⟩ = some (.method fn) := by
  obtain ⟨_,_,capture,_,_,_,_,_,_,code,slot⟩ := ran
  exact ⟨capture,code,slot⟩

end JsProof.Test262.AsyncClassAll

/-!
The public access is evaluated before the array argument. An asynchronous
generator is activated by its first next. It waits for the fresh array
without reading the element yet. Its resumed read checks the actual heap.
The ordinary method instead starts the private call on the constructor.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Test262.AsyncClassAll
open Values Objects Classes Classes.PrivateGenerator
open AsyncElements (bindSome)

structure Pending where
  array : ObjectId
  iterator : ObjectId
  owner : ObjectId
  receiver : ObjectId
  deriving Repr, DecidableEq

inductive Argument where
  | simple (x : Datum)
  | delegated (p : Pending)
  deriving Repr, DecidableEq

def issue (kind : Flavor) (call : Call) (w : World) : Option (Argument × Store) := do
  let receiver ← bound w.heap "C"
  match kind with
  | .method =>
    let _ ← direct w receiver call.name
    return (.simple call.argument,w.heap)
  | .generator =>
    let fn ← PrivateGenerator.select w receiver call.name
    let capture ← Classes.lookup fn w.table.methods
    let (array,args) ← materialize w.heap [call.argument]
    let (it,ready) := PrivateGenerator.start args capture.owner receiver [call.argument]
    return (.delegated ⟨array,it,capture.owner,receiver⟩,Generators.transition ready it .executing)

def Issued (kind : Flavor) (call : Call) (w : World) (arg : Argument) (after : Store) : Prop :=
  ∃ receiver fn, bound w.heap "C" = some receiver ∧
    match kind with
    | .method => Direct w receiver call.name fn ∧ arg = .simple call.argument ∧ after = w.heap
    | .generator =>
      ∃ capture arr args it suspended, Selected w receiver call.name fn ∧
        Classes.lookup fn w.table.methods = some capture ∧
        materialize w.heap [call.argument] = some (arr,args) ∧
        PrivateGenerator.start args capture.owner receiver [call.argument] = (it,suspended) ∧
        arg = .delegated ⟨arr,it,capture.owner,receiver⟩ ∧
        after = Generators.transition suspended it .executing

theorem issued {kind call w arg after} (ok : issue kind call w = some (arg,after)) :
    Issued kind call w arg after := by
  unfold issue at ok
  obtain ⟨receiver,binding,ok⟩ := bindSome ok
  cases kind with
  | method =>
    obtain ⟨fn,got,ok⟩ := bindSome ok
    cases ok
    exact ⟨receiver,fn,binding,direct_sound got,rfl,rfl⟩
  | generator =>
    obtain ⟨fn,got,ok⟩ := bindSome ok
    obtain ⟨capture,code,ok⟩ := bindSome ok
    obtain ⟨⟨arr,args⟩,array,ok⟩ := bindSome ok
    cases ok
    exact ⟨receiver,fn,binding,capture,arr,args,_,_,selected got,code,array,rfl,rfl,rfl⟩

theorem Issued.fresh {call w p after} (ok : Issued .generator call w (.delegated p) after) :
    ∃ suspended,
      w.heap.node p.array = none ∧ Dense after p.array [call.argument] ∧
      Generators.status suspended p.iterator =
        some (.suspendedStart (activation p.owner p.receiver [call.argument])) ∧
      Generators.status after p.iterator = some .executing := by
  obtain ⟨receiver,_,_,capture,arr,args,it,suspended,_,_,made,startedAt,equal,rfl⟩ := ok
  cases equal
  have creation := started args capture.owner receiver [call.argument]
  rw [startedAt] at creation
  obtain ⟨_,atStart,_,frame,_⟩ := creation
  obtain ⟨unused,_,dense,_⟩ := materialized made
  have retained := dense.frame frame
  exact ⟨suspended,unused,retained,atStart,Generators.status_transition _ _ _⟩

def unitValue : Option Descriptor → Option Datum
  | some (.data (.primitive x) true true true) => some x
  | _ => none

def Pending.read (p : Pending) (h : Store) : Option Datum := do
  let some .executing := Generators.status h p.iterator | none
  let o ← h.node p.array
  unitValue (o.own (Assign.indexKey 0))

theorem Pending.read_own {p : Pending} {h : Store} {x : Datum} (ok : p.read h = some x) :
    Generators.status h p.iterator = some .executing ∧
    ∀ call, Get call h p.array (Assign.indexKey 0) (.object p.array) 1
      (.normal (.primitive x),h) := by
  unfold read at ok
  split at ok
  · rename_i status
    obtain ⟨o,node,ok⟩ := bindSome ok
    unfold unitValue at ok
    split at ok
    · rename_i y own
      cases ok
      exact ⟨status,fun _ => ⟨_,.own node own,.data⟩⟩
    · cases ok
  · cases ok

def Pending.suspend (p : Pending) (h : Store) : Store :=
  Generators.transition h p.iterator (.suspendedYield (activation p.owner p.receiver []))

theorem Pending.yielded (p : Pending) (h : Store) :
    Generators.status (p.suspend h) p.iterator =
      some (.suspendedYield (activation p.owner p.receiver [])) ∧
    (∀ i, (p.suspend h).node i = h.node i) ∧
    (∀ address, findSlot (p.suspend h) address = findSlot h address) :=
  ⟨Generators.status_transition _ _ _,fun _ => rfl,fun _ => rfl⟩

end JsProof.Test262.AsyncClassAll
