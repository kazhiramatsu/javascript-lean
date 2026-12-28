import Test262AnnexConflictArgument

/-!
Match the placement of all four assertions and the complete eval argument. A callback must read bare f and must be checked against ReferenceError. The lexical envelope, function form, binding identifier, throw restrictions and loop exit are all read from source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexConflict
open AnnexEval (Reader Form Route branch actual globalCall message)
open GeneratorMeta (unpack repack)
open AsyncFromSync (take numberToken textToken)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)

def pair : Reader Text := fun ts => do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma,
    .word "function",.lp,.rp,.lc,.word "f",.semi,.rc] ts
  let t ← take [.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word "typeof",.word "f",.comma] (message t)
  let (v,t) ← textToken t
  pure (v,← take [.rp,.semi] (message t))

def head : Reader Site := fun ts =>
  match ts with
  | ⟨.lc,_⟩::t => do
    let (n,t) ← numberToken (← take [.word "let",.word "f",.eq] t)
    pure (.block n,← take [.semi] t)
  | ⟨.word "for",_⟩::t => do
    let t ← take [.lp,.word "let",.word "f"] t
    match t with
    | ⟨.word "in",_⟩::u => do
      pure (.enumeration,← take [.lc,.word "key",.colon,.number 0,.rc,.rp,.lc] u)
    | ⟨.word "of",_⟩::u => do pure (.iteration,← take [.lb,.number 0,.rb,.rp,.lc] u)
    | _ => do pure (.counted,← take [.semi,.semi,.rp,.lc] t)
  | ⟨.word "switch",_⟩::t => do
    let t ← take [.lp,.number 0,.rp,.lc,.word "default",.colon,.word "let",.word "f",.semi] t
    pure (.selection,t)
  | _ => do
    let t ← take [.word "try",.lc] ts
    let t ← take [.lc,.rc,.semi,.rc,.word "catch",.lp,.lc,.word "f",.rc,.rp,.lc]
      (← AsyncFromSync.start "throw" t)
    pure (.caught,t)

def conflict : Reader Case := fun ts => do
  let (site,t) ← head ts
  let (⟨form,.undef⟩,t) ← branch t | none
  let t ← match site with
    | .counted => take [.word "break",.semi,.rc] t
    | _ => take [.rc] t
  pure (⟨site,form⟩,t)

def inside : Reader (Case × Probes) := fun ts => do
  let (a,t) ← pair ts
  let (c,t) ← conflict t
  let (b,t) ← pair t
  pure ((c,⟨a,b⟩),t)

structure Source where
  route : Route
  chunks : List Text
  external : Option Probes

def source (ts : Tokens) : Option Source :=
  match ts with
  | ⟨.word "assert",_⟩::_ => do
    let (a,t) ← pair ts
    let ((route,chunks),t) ← globalCall t
    let (b,[]) ← pair t | none
    pure ⟨route,chunks,some ⟨a,b⟩⟩
  | ⟨.lp,_⟩::⟨.word "function",_⟩::_ => do
    let (chunks,[]) ← wrapper ts | none
    pure ⟨.procedure,chunks,none⟩
  | _ => do
    let ((route,chunks),[]) ← globalCall ts | none
    pure ⟨route,chunks,none⟩

def fromSource (raw : Source) : Option Program :=
  match raw.external with
  | some probes => do
    let c ← textArgument conflict raw.chunks
    pure ⟨raw.route,.outside,c,probes⟩
  | none => do
    let (c,probes) ← textArgument inside raw.chunks
    pure ⟨raw.route,.inside,c,probes⟩

def parse (ts : Tokens) := source ts >>= fromSource

inductive Linked (r : Source) : Program → Prop where
  | internal : r.external = none → Decoded inside r.chunks (c,probes) →
      Linked r ⟨r.route,.inside,c,probes⟩
  | external : r.external = some probes → Decoded conflict r.chunks c →
      Linked r ⟨r.route,.outside,c,probes⟩

theorem linked {ts p} (ok : parse ts = some p) : ∃ raw, source ts = some raw ∧ Linked raw p := by
  obtain ⟨raw,found,ok⟩ := unpack ok
  refine ⟨_,found,?_⟩
  rw [fromSource] at ok
  cases h : raw.external with
  | none =>
    rw [h] at ok
    obtain ⟨⟨_,_⟩,read,eq⟩ := unpack ok
    cases eq
    exact .internal h (text_sound read)
  | some p =>
    rw [h] at ok
    obtain ⟨_,read,eq⟩ := unpack ok
    cases eq
    exact .external h (text_sound read)

end JsProof.Test262.AnnexConflict
