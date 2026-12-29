import Test262BufferSlots
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.BufferSlots.Tests

open JsProof.Values JsProof.Objects JsProof.Objects.Buffers


def source (s : String) : Option Program := do
  let .ok ts := lex s | none
  parse ts

def runText (s : String) : Option Record := do run false (← source s)

def supports (s : String) (helper : Bool := false) : Bool :=
  (source s).any (approved helper)

def make := "var sab1=new SharedArrayBuffer(11,{maxByteLength:26});"
def normal := make ++ "assert.sameValue(sab1.maxByteLength,26);"
def ordinary := "var ab=new ArrayBuffer(9,{maxByteLength:11});"
def detach := "$DETACHBUFFER(ab);"
def previous := "assert.sameValue(ab.resizable,true);"
def both := ordinary ++ previous ++ detach ++ previous

example : runText both = some ⟨2,1,[.detached (some 11)]⟩ := by kernel_rfl
example : runText normal = some ⟨1,0,[.shared 11 (some 26)]⟩ := by kernel_rfl
example : supports normal = true := by kernel_rfl
example : supports both true = true := by kernel_rfl

#guard !supports both
#guard !supports normal true
#guard supports (both ++ normal) true
#guard !supports (normal ++ normal)
#guard !supports (make ++ "assert.sameValue(ab.maxByteLength,26);")
#guard !supports (make ++ "$DETACHBUFFER(sab1);assert.sameValue(sab1.byteLength,0);") true
#guard !supports (make ++ "assert.sameValue(sab1.resizable,true);")
#guard !supports (make ++ "assert.sameValue(sab1.maxByteLength,11);")
#guard !supports (make ++ "assert.sameValue(sab1.maxByteLength,26,step());")
#guard !supports (make ++ "assert.sameValue(sab1.detached,false);")
#guard !supports (ordinary ++ detach ++ "assert.sameValue(ab.resizable,false);") true
#guard !supports (ordinary ++ detach ++ "assert.sameValue(ab.maxByteLength,11);") true
#guard supports (ordinary ++ detach ++ "assert.sameValue(ab.maxByteLength,0,'ok');") true
#guard supports (ordinary ++ detach ++ "assert.sameValue(ab.byteLength,0);") true
#guard supports (ordinary ++ "assert.sameValue(ab.detached,false);" ++ detach ++
  "assert.sameValue(ab.detached,true);") true
#guard !supports (ordinary ++ "$DETACHBUFFER(sab1);" ++ previous) true
#guard !supports (ordinary ++ detach ++ detach ++ previous) true
#guard !supports ("var ab=new ArrayBuffer(2,{maxByteLength:1});" ++ previous)
#guard !supports ("var ab=new ArrayBuffer(1,{maxByteLength:65537});" ++ previous)
#guard !supports ("var ab=new ArrayBuffer(65537);assert.sameValue(ab.byteLength,65537);")
#guard !supports ("var ArrayBuffer=new ArrayBuffer(9);assert.sameValue(ArrayBuffer.byteLength,9);")
#guard !supports ("var ab=new ArrayBuffer(0);assert.sameValue(ab.byteLength,false);")
#guard supports ("var ab=new ArrayBuffer(0,{maxByteLength:0});" ++ previous)
#guard supports ("var ab=new ArrayBuffer(0);assert.sameValue(ab.resizable,false);")
#guard supports (make ++ "assert.sameValue(sab1.growable,true);")
#guard supports (make ++ "assert.sameValue(sab1.byteLength,11);")
#guard !supports ""
#guard !supports (normal ++ ";someOtherEffect();")

def sourceCall (k : String) (shared := false) :=
  "Object.getOwnPropertyDescriptor(" ++ (if shared then "Shared" else "") ++
   "ArrayBuffer.prototype,'" ++ k ++ "')"
def getter := "var getter=" ++ sourceCall "byteLength" true ++ ".get;"
def ty := "assert.sameValue(typeof getter,'function');"
def reject (body : String) :=
  "assert.throws(TypeError,function(){ " ++ body ++ ";},'wrong receiver');"
def call (arg : String) := reject ("getter.call(" ++ arg ++ ")")
def named := "var growable=" ++ sourceCall "growable" true ++
  ";var getter=growable.get;var ab=new ArrayBuffer(4);" ++ ty ++ call "ab"
def write := "Object.defineProperties(ab,{growable:growable});"
def inside := "Object.defineProperties(ab,{growable});ab.growable"
def shadow := named ++ write ++ reject "ab.growable"
def tx := named ++ reject inside

example : supports shadow = true := by kernel_rfl
example : runText tx = some ⟨3,0,[.array 4 none]⟩ := by kernel_rfl
example : runText (getter ++ reject "var ab=new ArrayBuffer(4); getter.call(ab)") =
    some ⟨1,0,[.array 4 none]⟩ := by kernel_rfl
example : rejectCopy (.byteLength true) (described (.byteLength true) (some (.shared 8 none)))
    = false := by kernel_rfl

#guard supports named
#guard supports (getter ++ ty ++ reject "getter()")
#guard supports (reject "ArrayBuffer.prototype.byteLength")
#guard supports (reject "SharedArrayBuffer.prototype.growable")
#guard !supports (reject "SharedArrayBuffer.prototype.detached")
#guard !supports (named ++ reject "ab.growable")
#guard !supports (named ++ write ++ reject "ab.byteLength")
#guard !supports (named ++ "Object.defineProperties(ab,{growable:null});" ++ reject "ab.growable")
#guard !supports (named ++ reject "Object.defineProperties(ab,{growable});growable")
#guard !supports (getter ++ reject "getter(1)")
#guard !supports (getter ++ "assert.throws(RangeError,function(){ getter(); });")
#guard !supports (getter ++ "assert.throws(TypeError,function(){ throw 1; getter(); });")
#guard !supports (getter ++ "assert.sameValue(typeof getter,'object');" ++ reject "getter()")
#guard !supports ("var getter=" ++ sourceCall "length" ++ ".get;" ++ reject "getter()")
#guard !supports ("var byteLength=" ++ sourceCall "detached" ++
  ";var getter=byteLength.get;var sab=new SharedArrayBuffer(4);" ++ call "sab")
#guard !supports ("var growable=" ++ sourceCall "growable" true ++
  ";var getter=growable.get;var sab=new SharedArrayBuffer(4);" ++ ty ++ call "sab")

def prim := getter ++ call "undefined" ++ call "null" ++ call "42" ++ call "'1'" ++
  call "true" ++ call "false" ++ "var s=Symbol('s');" ++ call "s"
def objs (ta d : String) := getter ++ ty ++ call "{}" ++ call "[]" ++
  "var ta=new Int8Array(" ++ ta ++ ");" ++ call "ta" ++
  "var dv=new DataView(new " ++ d ++ "ArrayBuffer(8),0);" ++ call "dv"

example : runText prim = some ⟨7,0,[]⟩ := by kernel_rfl
example : runText (objs "new SharedArrayBuffer(8)" "Shared") = some ⟨5,0,[]⟩ := by kernel_rfl
#guard supports (objs "8" "")
#guard !supports (objs "9" "")
#guard !supports (prim ++ call "s")
#guard !supports (getter ++ call "null")


end JsProof.Test262.BufferSlots.Tests

#print axioms JsProof.Objects.Buffers.Slots
#print axioms JsProof.Objects.Buffers.Slots.isShared
#print axioms JsProof.Objects.Buffers.Slots.limit
#print axioms JsProof.Objects.Buffers.Slots.ceiling
#print axioms JsProof.Objects.Buffers.Slots.size
#print axioms JsProof.Objects.Buffers.Slots.Valid
#print axioms JsProof.Objects.Buffers.Slots.create
#print axioms JsProof.Objects.Buffers.Slots.detach
#print axioms JsProof.Objects.Buffers.Slots.project
#print axioms JsProof.Objects.Buffers.Accessor
#print axioms JsProof.Objects.Buffers.Accessor.shared
#print axioms JsProof.Objects.Buffers.Accessor.name
#print axioms JsProof.Objects.Buffers.matchesBrand
#print axioms JsProof.Objects.Buffers.sizeValue
#print axioms JsProof.Objects.Buffers.flagValue
#print axioms JsProof.Objects.Buffers.response
#print axioms JsProof.Objects.Buffers.inspect
#print axioms JsProof.Objects.Buffers.rejected
#print axioms JsProof.Objects.Buffers.accepted
#print axioms JsProof.Objects.Buffers.created
#print axioms JsProof.Objects.Buffers.detached_iff
#print axioms JsProof.Objects.Buffers.after_detach
#print axioms JsProof.Objects.Buffers.resized
#print axioms JsProof.Objects.Buffers.Accessor.key
#print axioms JsProof.Objects.Buffers.accessor
#print axioms JsProof.Objects.Buffers.realm
#print axioms JsProof.Objects.Buffers.receiver
#print axioms JsProof.Objects.Buffers.dispatch
#print axioms JsProof.Objects.Buffers.lookup
#print axioms JsProof.Objects.Buffers.selected
#print axioms JsProof.Objects.Buffers.inherited
#print axioms JsProof.Objects.Buffers.read_inherited
#print axioms JsProof.Objects.Buffers.prototype
#print axioms JsProof.Objects.Buffers.no_slots
#print axioms JsProof.Objects.Buffers.inherited_return
#print axioms JsProof.Objects.Buffers.described
#print axioms JsProof.Objects.Buffers.extract
#print axioms JsProof.Objects.Buffers.extracted
#print axioms JsProof.Objects.Buffers.hooks
#print axioms JsProof.Objects.Buffers.packet
#print axioms JsProof.Objects.Buffers.transplant
#print axioms JsProof.Objects.Buffers.installed
#print axioms JsProof.Objects.Buffers.copied
#print axioms JsProof.Objects.Buffers.after_copy
#print axioms JsProof.Objects.Buffers.copy_fails_at_get
#print axioms JsProof.Test262.BufferSlots.Group
#print axioms JsProof.Test262.BufferSlots.Group.probes
#print axioms JsProof.Test262.BufferSlots.Group.creates
#print axioms JsProof.Test262.BufferSlots.query
#print axioms JsProof.Test262.BufferSlots.Observes
#print axioms JsProof.Test262.BufferSlots.query_iff
#print axioms JsProof.Test262.BufferSlots.transition
#print axioms JsProof.Test262.BufferSlots.exercise
#print axioms JsProof.Test262.BufferSlots.Exercised
#print axioms JsProof.Test262.BufferSlots.exercise_iff
#print axioms JsProof.Test262.BufferSlots.Exercised.after
#print axioms JsProof.Test262.BufferSlots.batch
#print axioms JsProof.Test262.BufferSlots.Checked
#print axioms JsProof.Test262.BufferSlots.Checked.finished
#print axioms JsProof.Test262.BufferSlots.batch_iff
#print axioms JsProof.Test262.BufferSlots.Install
#print axioms JsProof.Test262.BufferSlots.Family
#print axioms JsProof.Test262.BufferSlots.Family.slots
#print axioms JsProof.Test262.BufferSlots.Family.copies
#print axioms JsProof.Test262.BufferSlots.Family.args
#print axioms JsProof.Test262.BufferSlots.Family.prepare
#print axioms JsProof.Test262.BufferSlots.backing_not_receiver
#print axioms JsProof.Test262.BufferSlots.denied
#print axioms JsProof.Test262.BufferSlots.denied_iff
#print axioms JsProof.Test262.BufferSlots.rejectCopy
#print axioms JsProof.Test262.BufferSlots.rejectCopy_iff
#print axioms JsProof.Test262.BufferSlots.calls
#print axioms JsProof.Test262.BufferSlots.Denials
#print axioms JsProof.Test262.BufferSlots.whenever
#print axioms JsProof.Test262.BufferSlots.calls_iff
#print axioms JsProof.Test262.BufferSlots.Denials.preserved
#print axioms JsProof.Test262.BufferSlots.onPrototype
#print axioms JsProof.Test262.BufferSlots.onPrototype_iff
#print axioms JsProof.Test262.BufferSlots.lex
#print axioms JsProof.Test262.BufferSlots.scanned
#print axioms JsProof.Test262.BufferSlots.Read.ascii
#print axioms JsProof.Test262.BufferSlots.Read.take
#print axioms JsProof.Test262.BufferSlots.Read.finish
#print axioms JsProof.Test262.BufferSlots.Read.family
#print axioms JsProof.Test262.BufferSlots.Read.choose
#print axioms JsProof.Test262.BufferSlots.Read.field
#print axioms JsProof.Test262.BufferSlots.Read.named
#print axioms JsProof.Test262.BufferSlots.Read.value
#print axioms JsProof.Test262.BufferSlots.Read.same
#print axioms JsProof.Test262.BufferSlots.Read.options
#print axioms JsProof.Test262.BufferSlots.Read.detached
#print axioms JsProof.Test262.BufferSlots.Read.group
#print axioms JsProof.Test262.BufferSlots.Read.groups
#print axioms JsProof.Test262.BufferSlots.Program
#print axioms JsProof.Test262.BufferSlots.Read.beginThrows
#print axioms JsProof.Test262.BufferSlots.Read.throws
#print axioms JsProof.Test262.BufferSlots.Read.invoked
#print axioms JsProof.Test262.BufferSlots.Read.probe
#print axioms JsProof.Test262.BufferSlots.Read.viaPrototype
#print axioms JsProof.Test262.BufferSlots.Read.descriptor
#print axioms JsProof.Test262.BufferSlots.Read.checkedType
#print axioms JsProof.Test262.BufferSlots.Read.primitiveChecks
#print axioms JsProof.Test262.BufferSlots.Read.backing
#print axioms JsProof.Test262.BufferSlots.Read.objectChecks
#print axioms JsProof.Test262.BufferSlots.Read.creation
#print axioms JsProof.Test262.BufferSlots.Read.localCheck
#print axioms JsProof.Test262.BufferSlots.Read.simple
#print axioms JsProof.Test262.BufferSlots.Read.define
#print axioms JsProof.Test262.BufferSlots.Read.placement
#print axioms JsProof.Test262.BufferSlots.Read.foreign
#print axioms JsProof.Test262.BufferSlots.Read.viaDescriptor
#print axioms JsProof.Test262.BufferSlots.Read.positive
#print axioms JsProof.Test262.BufferSlots.parse
#print axioms JsProof.Test262.BufferSlots.Record
#print axioms JsProof.Test262.BufferSlots.total
#print axioms JsProof.Test262.BufferSlots.detaches
#print axioms JsProof.Test262.BufferSlots.Program.withDetach
#print axioms JsProof.Test262.BufferSlots.Family.record
#print axioms JsProof.Test262.BufferSlots.run
#print axioms JsProof.Test262.BufferSlots.Runs
#print axioms JsProof.Test262.BufferSlots.Runs.result
#print axioms JsProof.Test262.BufferSlots.run_iff
#print axioms JsProof.Test262.BufferSlots.Runs.helper
#print axioms JsProof.Test262.BufferSlots.Runs.deterministic
#print axioms JsProof.Test262.BufferSlots.succeeds
#print axioms JsProof.Test262.BufferSlots.check
#print axioms JsProof.Test262.BufferSlots.Effects
#print axioms JsProof.Test262.BufferSlots.succeeds_iff
#print axioms JsProof.Test262.BufferSlots.check_iff
#print axioms JsProof.Test262.BufferSlots.Pass
#print axioms JsProof.Test262.BufferSlots.pass_both
#print axioms JsProof.Test262.BufferSlots.pass_sloppy
#print axioms JsProof.Test262.BufferSlots.pass_strict
#print axioms JsProof.Test262.BufferSlots.replay
#print axioms JsProof.Test262.BufferSlots.approved
#print axioms JsProof.Test262.BufferSlots.Verified
#print axioms JsProof.Test262.BufferSlots.verified
#print axioms JsProof.Test262.BufferSlots.Verified.replay
