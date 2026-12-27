import Test262ClassFactorySyntax

/-!
A no-substitution template with no escapes or CR characters has the
same cooked text as its ASCII contents. Backticks, substitutions and
comments cannot be hidden inside the accepted opening declaration.
The generated Script or FunctionBody is tokenized separately from its
surrounding binding and invocations.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Factory
open Values Objects

def fence : List Char → List Char × Option (List Char)
  | [] => ([],none)
  | c::cs =>
    if c = Char.ofNat 96 then ([],some cs)
    else
      let (before,rest) := fence cs
      (c::before,rest)

def interpolation : List Char → Bool
  | [] => false
  | c::cs => (c == '$' && cs.head? == some '{') || interpolation cs

def lexAll (s : String) : Result Tokens := do
  let chars := bytes s
  let (before,rest) := fence chars
  match rest with
  | none => return .plain (← Classes.lexAll s)
  | some tail =>
    if chars.any (fun c => c.toNat ≥ 128 || c == '\\' || c == '/' || c == '\r') then
      reject "unsupported-token" "template outside the closed grammar"
    else
      let (inner,suffix) := fence tail
      let some after := suffix | reject "unsupported-token" "unclosed template"
      if interpolation inner || after.any (fun c => c.toNat == 96) then
        reject "unsupported-token" "only one substitution-free template is supported"
      else
        let text := String.ofList inner
        return .template (← Classes.lexAll (String.ofList before)) text
          (← Classes.lexAll text) (← Classes.lexAll (String.ofList after))

theorem fenced {chars front rest} (ok : fence chars = (front,some rest)) :
    chars = front ++ Char.ofNat 96 :: rest := by
  induction chars generalizing front with
  | nil => cases ok
  | cons c cs ih =>
    rw [fence] at ok
    split at ok
    · rename_i tick
      have eq : c = Char.ofNat 96 := tick
      cases ok
      rw [eq]
      rfl
    · cases cut : fence cs with
      | mk first after =>
        rw [cut] at ok
        cases ok
        exact congrArg (List.cons c) (ih cut)

theorem no_hole (before after : List Char) :
    interpolation (before ++ '$'::'{'::after) = true := by
  induction before with
  | nil => rfl
  | cons c cs ih =>
    rw [List.cons_append,interpolation,ih]
    exact Bool.or_true _
end JsProof.Test262.Classes.Factory
