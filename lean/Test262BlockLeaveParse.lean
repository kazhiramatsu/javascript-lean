import Test262BlockLeaveRead

/-!
Loop tests must be strict less-than. The update must advance the same variable. A one-shot do-while always requires a literal false test and the unreachable failing assertion remains in the command tree.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockLeave
open Values (Text Number)
open GeneratorMeta (V key ascii num str unpack repack)
open BlockBindings (Binder Literal Atom Expr Event Op Cmd Exit Exec run run_iff restore literal noneCmd sequence)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)

namespace Read

def iteration (x : String) : Reader (Nat × Iteration) := fun ts => do
  let t ← take [.word "for",.lp,.word "var",.word x,.eq,.number 0,.semi,.word x,.word "<"] ts
  let (limit,t) ← numberToken t
  guard (0 < limit ∧ limit ≤ 10)
  let (s,t) ← textToken (← initX (← take [.semi,.increment,.word x,.rp,.lc] t))
  match t with
  | ⟨.plus,_⟩ :: t => do pure ((limit,⟨s,true⟩),← take [.word x,.semi] t)
  | _ => do pure ((limit,⟨s,false⟩),← take [.semi] t)

def forBody : Reader Counted := fun ts => do
  match ts with
  | ⟨.word "label",_⟩ :: ⟨.colon,_⟩ :: rest => do
    let ((n,a),t) ← iteration "i" rest
    let (b,t) ← iteration "j" t
    let t ← jump true "label" t
    pure (⟨n,a,some b⟩,← take [.rc,.rc] t)
  | _ => do
    let ((n,a),t) ← iteration "i" ts
    pure (⟨n,a,none⟩,← take [.rc] (← jump true "" t))

def counted (helper : Bool) : Reader Program := fun ts => do
  let (loop,t) ← forBody ts
  let (after,t) ← probe helper t
  let (v,t) ← invocation t
  let vars := if loop.inner.isSome then ["i","j"] else ["i"]
  let locals := ("x" :: vars).map (fun x => Binder.mk x false)
  let prepare := Cmd.seq (before v)
    (.seq (BlockBindings.initParameters vars []) (.step (.write "i" (literal (.number 0)))))
  pure ({helper,locals,before := prepare,middle := .counted loop,after},t)

def paired (cont : Bool) : Reader Program := fun ts => do
  let t ← if cont then take [.word "do",.lc] ts else take [.lc] ts
  let (x,t) ← declaration t
  let (first,t) ← if cont then probe false t else pure (noneCmd,t)
  let label := if cont then "" else "L"
  let t ← if cont then take [.lc] t else take [.word label,.colon,.lc] t
  let (y,t) ← declaration t
  let (check,t) ← probe false t
  let t ← jump cont label t
  let t ← take [.word "assert",.lp,.word "false",.rp,.semi,.rc] t
  let (last,t) ← if cont then pure (noneCmd,t) else probe false t
  let t ← if cont then take [.rc,.word "while",.lp,.word "false",.rp,.semi] t else take [.rc] t
  let body := localX (literal y) (.seq check (.seq (.step (.jump cont label)) (.step .fail)))
  let p : Program :=
    { helper := false, locals := [⟨"x",false⟩], before := sequence (before x) first,
      middle := .jump cont label body, after := last, probes := 2 }
  pure (p,t)

def wrapper (helper outer : Bool) : Reader Program := fun ts => do
  let t ← take [.lp,.word "function",.lp,.word "x",.rp,.lc] ts
  if outer then through helper true t
  else through helper false t <|> labeled helper t <|> counted helper t

def script (ts : Tokens) : Option (Program × Tokens) :=
  match ts with
  | ⟨.word "function",_⟩ :: t => do
    let t ← take [.word "f",.lp,.rp,.lc,.rc] t
    wrapper true false t
  | ⟨.word "try",_⟩ :: ⟨.lc,_⟩ :: t => wrapper false true t
  | ⟨.word "do",_⟩ :: _ => paired true ts
  | ⟨.lc,_⟩ :: _ => paired false ts
  | _ => wrapper false false ts

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  guard (0 < p.probes)
  pure p

theorem parse_iff {ts p} :
    parse ts = some p ↔ Read.script ts = some (p,[]) ∧ 0 < p.probes := by
  constructor
  · intro ok
    obtain ⟨⟨_,tail⟩,source,ok⟩ := unpack ok
    cases tail with
    | nil =>
      obtain ⟨_,count,ok⟩ := unpack ok
      cases ok
      exact ⟨source,allowed count⟩
    | cons => cases ok
  · rintro ⟨source,count⟩
    exact repack source (repack (permit count) rfl)

end JsProof.Test262.BlockLeave
