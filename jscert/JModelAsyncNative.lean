import JModelAsyncMachine
import Test262AsyncNative

/-!
Function.prototype.toString is called directly or obtained as the
receiver's own conversion method. The String path stops at the first
abrupt result. Only a TypeError reaches the successful catch branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.NativeClient
open Test262 AsyncMachine Flow.Linear
open AsyncNative (Event stringify)

abbrev Log := List Event

def emit (e : Event) : Code Log Unit := .read fun xs => .write (xs ++ [e]) (.done ())

def enter : AsyncNative.Path → Code Log AsyncNative.Receiver
  | .direct r => (emit .call).bind fun _ => .done r
  | .stringHint =>
    (emit .string).bind fun _ => (emit .readToString).bind fun _ => .done (.obj .ordinary)

def call (p : AsyncNative.Path) : Code Log AsyncNative.Result :=
  (enter p).bind fun r => (emit .builtin).bind fun _ => .done (stringify r)

def expect (p : AsyncNative.Path) : Code Log Unit :=
  (call p).bind fun r => match r with
  | .typeError => emit .caught
  | _ => .blocked "expected TypeError"

variable {W : Type} {w : W} {p : AsyncNative.Path} {xs ys : Log} {r : AsyncNative.Result}

theorem call_eq (p : AsyncNative.Path) (xs : Log) :
    effect (call p) xs = some (stringify p.receiver,xs ++ p.enter) := by
  cases p with
  | direct receiver =>
    change some (stringify receiver,(xs ++ [Event.call]) ++ [Event.builtin]) = _
    rw [List.append_assoc]
    rfl
  | stringHint =>
    change some (stringify (.obj .ordinary),
      ((xs ++ [Event.string]) ++ [Event.readToString]) ++ [Event.builtin]) = _
    rw [List.append_assoc,List.append_assoc]
    rfl

theorem called : Ends (Cell.right.embed (call p)) (w,xs) r (w,ys) ↔
    AsyncNative.run p = (r,p.enter) ∧ ys = xs ++ p.enter := by
  rw [preserved,and_iff_right rfl,relation,runs_iff,call_eq,AsyncNative.run]
  constructor <;> intro h
  · cases h; exact ⟨rfl,rfl⟩
  · obtain ⟨h,rfl⟩ := h; cases h; rfl

theorem caught : Ends (Cell.right.embed (expect p)) (w,xs) () (w,ys) ↔
    p.receiver.callable = false ∧ ys = xs ++ p.enter ++ [.caught] := by
  rw [preserved,and_iff_right rfl,relation,runs_iff,expect,Flow.Linear.sequence,call_eq,
    ← AsyncNative.error_iff]
  cases stringify p.receiver with
  | typeError =>
    change some ((),xs ++ p.enter ++ [Event.caught]) = _ ↔ _
    constructor
    · intro h; cases h; exact ⟨rfl,rfl⟩
    · rintro ⟨_,rfl⟩; rfl
  | _ =>
    constructor
    · intro bad; cases bad
    · rintro ⟨bad,_⟩; cases bad

theorem observation : Ends (Cell.right.embed (expect p)) (w,[]) () (w,ys) ↔
    AsyncNative.observe p = some ys := by
  rw [caught,List.nil_append,AsyncNative.observed_iff]

theorem file {Q R : Type} {sys : Flow.System W Q R} {mode : Bool} {src : String} :
    AsyncNative.Pass mode src ↔ Accepted sys w AsyncNative.lexAll AsyncNative.parse mode src
      (fun p => Ends (Cell.right.embed (expect p)) (w,[]) () (w,p.enter ++ [.caught])) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,q,lex,read,_,_,seen⟩
    exact ⟨ts,q,lex,read,observation.mpr seen⟩
  · rintro ⟨ts,q,lex,read,seen⟩
    have bad := (caught.mp seen).1
    exact ⟨ts,q,lex,read,bad,by rw [AsyncNative.run,AsyncNative.error_iff.mpr bad],
      observation.mp seen⟩

end JsProof.JSCert.Registered.NativeClient
