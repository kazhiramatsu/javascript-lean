import Test262RegExpThrowSubject

/-! For lastIndex, first install the fresh object, then recover that
same object from the regexp through [[Get]]. ToString of the argument
is a pure literal conversion. Test additionally resolves exec after
that conversion. The subsequent ToNumber is required to throw. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpThrow
open Objects
open Values (Text)
open RegExpCursor (Context Method)
open StringScripts (World getter)
open RegExpMatch (Lookup)
open StringCast (Frame Fields load Initialized initialized)
open RegExpMatchReject (put written)
open Strings.Composition (text)

def access (c : Context) (m : Method) (x : Frame) (v : Objects.Value) (s : Text) :=
  Strings.allowed s && RegExpCore.supported c.code s &&
  (m.lookup c.id).check x.heap && (Method.exec.lookup c.id).check x.heap &&
  (Lookup.mk c.id RegExpExec.lastKey v).check x.heap

structure Ready (c : Context) (m : Method) (x : Frame) (v : Objects.Value) (s : Text) : Prop where
  valid : Text.Representable s
  supported : RegExpCore.supported c.code s = true
  method : (m.lookup c.id).Read x.heap
  exec : (Method.exec.lookup c.id).Read x.heap
  get : (Lookup.mk c.id RegExpExec.lastKey v).Read x.heap

theorem ready (ok : access c m x v s = true) : Ready c m x v s := by
  obtain ⟨a,get⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨b,exec⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨d,method⟩ := Bool.and_eq_true_iff.mp b
  obtain ⟨valid,supported⟩ := Bool.and_eq_true_iff.mp d
  exact ⟨Strings.allowed_iff.mp valid,supported,Lookup.read method,Lookup.read exec,Lookup.read get⟩

def Failed (x : Frame) (v reason : Objects.Value) (t : World) :=
  let lib := (ops x.methods).strings
  Strings.Coerced lib x.heap v .number lib.codec.asNumber (.throwValue reason,t)

theorem offset_call (found : Ready c m x v s) (bad : Failed x v reason t) :
    AtCall c m x (text s) reason t := by
  have hit : RegExpCore.IndexThrow (ops x.methods) x.heap c.id reason t :=
    ⟨v,x.heap,found.get,bad⟩
  cases m with
  | exec => exact RegExpCore.index_throw c.branded found.valid found.supported hit
  | test => exact RegExpCore.index_test_throw c.branded found.valid found.supported hit found.exec

def offset (c : Context) (m : Method) (h : World) (fs : Fields) (s : Text) :
    Option (Objects.Value × World) := do
  let (v,x) ← load ⟨h,[]⟩ (.object fs)
  let w ← put x.heap c.id RegExpExec.lastKey v
  if access c m {x with heap := w} v s then
    failure (Strings.toNumber (ops x.methods).strings w v)
  else none

def Offset (c : Context) (m : Method) (h : World) (fs : Fields) (s : Text)
    (reason : Objects.Value) (t : World) :=
  ∃ v x w, Initialized ⟨h,[]⟩ (.object fs) v x ∧
    Objects.Set getter x.heap c.id RegExpExec.lastKey v (.object c.id) 3 (.normal true,w) ∧
    Ready c m {x with heap := w} v s ∧ Failed {x with heap := w} v reason t ∧
    AtCall c m {x with heap := w} (text s) reason t

theorem offset_failed (ok : offset c m h fs s = some (reason,t)) : Offset c m h fs s reason t := by
  obtain ⟨⟨v,x⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨w,write,done⟩ := Assign.bind_some_iff.mp rest
  split at done
  next yes =>
    have bad : Failed {x with heap := w} v reason t :=
      Strings.coerce_iff.mp (failure_iff.mp done)
    exact ⟨v,x,w,initialized made,written write,ready yes,bad,offset_call (ready yes) bad⟩
  next => cases done

end JsProof.Test262.RegExpThrow
