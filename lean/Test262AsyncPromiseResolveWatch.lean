import Test262AsyncPromiseResolvePrelude

/-!
The observer selects its successful arm from the source. A helper returns the observed reaction's actual promise. A direct guard reports a nonempty failure message and returns before the terminal notification. A late-counter check has no such return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseResolve
open PromiseMethod (Scope Command Handler Link take)

structure Arm where
  success : Bool
  code : List Command
  late : Option Values.Text := none

def guardTest : PromiseMethod.Test → Bool
  | .truth .argument | .typeError .argument => true
  | .strict .argument x | .same .argument x => argumentExpr x
  | _ => false

def complaint : List Command → Bool
  | [.report (.literal (.text message))] => !message.isEmpty
  | _ => false

def lateGuard (scope : Scope) (input : Tokens) : Option (Values.Text × Tokens) := do
    guard (scope.free "lateCallCount")
    let ⟨.str msg,_⟩ :: more ← take [.word "if",.lp,.word "lateCallCount",.word ">",
      .number 0,.rp,.lc,.word "$DONE",.lp] input | none
    guard (!msg.isEmpty)
    return (msg,← take [.rp,.semi,.rc] more)
def direct : Scope → Nat → Reader Arm
  | _,0,_ => none
  | s,n+1,ts => do
    if let some (msg,rest) := lateGuard s ts then
      let tail ← take [.word "$DONE",.lp,.rp,.semi,.rc] rest
      return (⟨true,[.report PromiseMethod.undefined],some msg⟩,tail)
    let (cmd,tail) ← PromiseMethod.command s ts
    match cmd with
    | .unless cond msg =>
      guard (guardTest cond && !msg.isEmpty)
      let (next,rest) ← direct s n tail
      guard next.success
      return ({next with code := cmd :: next.code},rest)
    | .report (.literal .undef) => return (⟨true,[cmd],none⟩,← take [.rc] tail)
    | _ =>
      guard (complaint [cmd])
      return (⟨false,[cmd],none⟩,← take [.rc] tail)

def readArm (s : Scope) (helper : Bool) : Reader Arm := fun ts => do
  let (names,tail) ← PromiseMethod.formals (← take [.word "function",.lp] ts)
  guard (names.length ≤ 1)
  let frame := {s with callback := true, argument := names.head?}
  let body ← take [.lc] tail
  if !helper then return ← direct frame 12 body
  let (cmd,rest) ← PromiseMethod.command frame body
  match cmd with
  | .exit true .testError => return (⟨false,[cmd],none⟩,← take [.rc] rest)
  | .assert test =>
    guard (guardTest test)
    return (⟨true,[cmd],none⟩,← take [.rc] rest)
  | _ => none

def reader (s : Scope) (name : String) : Reader Watch := fun ts => do
  let lead := take [.word "asyncTest",.lp,.word "function",.lp,.rp,.lc,.word "return"] ts
  let helper := lead.isSome
  let ts := lead.getD ts
  guard (!helper || PromiseMethod.sameLine ts)
  let tail ← take [.word name,.dot,.word "then",.lp] ts
  let (a,rest) ← readArm s helper tail
  let (before,ok,rest) ← if let some more := take [.rp,.dot,.word "then",.lp] rest then do
      guard (!helper && !a.success)
      let (ok,tail) ← readArm s false more
      pure ([Link.thenPair (.callback a.code) .absent],ok,tail)
    else pure ([],a,rest)
  let (err,more) ← readArm s helper (← take [.comma] rest)
  guard (ok.success != err.success && err.late.isNone)
  let endOfCall ← take [.rp,.semi] more
  let last ← if helper then take [.rc,.rp,.semi] endOfCall else some endOfCall
  return (⟨before,.callback ok.code,.callback err.code,err.success,ok.late,helper⟩,last)

end JsProof.Test262.AsyncPromiseResolve
