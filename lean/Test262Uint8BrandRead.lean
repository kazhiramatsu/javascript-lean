import Test262Uint8BrandProgram

/-!
Check the callback guard, allocation count, option trap, exact method path, call receivers, argument counts, and harness selection. The trailing passthrough arguments on the two final assertions in the base64 test do not select callback factories.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Brand
open JsProof.Values JsProof.Objects JsProof.Objects.TypedArrays
open TypedArrayFamily TypedArraySetup TypedArrayStates TypedArrayInstances
open Uint8Guard (Hook Method State prepare optionArg fresh wrong_brand brand)

open JsProof.Test262.Runtime (Lexeme Tokens)
open Uint8Store.Read (Parts str)
open Uint8Guard.Read (consume has numbers letVar getter empty raise throws)

namespace Read

def ctor : Element → String
  | .uint8 => "Uint8Array"
  | .clamped => "Uint8ClampedArray"
  | .int8 => "Int8Array"
  | _ => ""

def options (m : Format) : Parts :=
  match m with
  | .hex => []
  | .base64 =>
    empty "options" ++ getter "options" "alphabet"
      (raise "options.alphabet accessed despite incompatible receiver")

def direct (m : Format) : Parts :=
  match m with
  | .hex => []
  | .base64 => [.comma,.word "null",.comma,.lb,str "passthrough",.rb]

def path (m : Format) : Parts :=
  [.word "Uint8Array",.dot,.word "prototype",.dot,.word m.method.key]

def invocation (m : Format) (receiver : Option Parts) : Parts :=
  let arg : Parts := match m with | .hex => [] | .base64 => [.word "options"]
  let params : Parts := match m with | .hex => [] | .base64 => [.comma] ++ arg
  let ref : Parts := match receiver with
    | some r => path m ++ [.dot,.word "call",.lp] ++ r ++ params
    | none => [.word m.method.key,.lp] ++ arg
  ref ++ [.rp,.semi]

def extra (m : Format) (v : Option Parts) : Parts :=
  [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc] ++ invocation m v ++ [.rc] ++ direct m ++ [.rp,.semi]

def terms (p : Program) : Parts :=
  let m := p.format
  letVar m.method.key ++ path m ++ [.semi] ++ options m ++
   [.word "testWithTypedArrayConstructors",.lp,.word "function",.lp,.word "TA",.comma,
    .word "makeCtorArg",.rp,.lc,.word "if",.lp,.word "TA",.same,.word (ctor p.skip),
    .rp,.word "return",.semi] ++
    letVar "sample" ++ [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp,.number p.count,
    .rp,.rp,.semi] ++ throws (invocation m (some [.word "sample"])) ++
    [.rc] ++ direct m ++ [.rp,.semi] ++ extra m (some [.lb,.rb]) ++ extra m none

def candidate (ts : Tokens) : Option Program := do
  let [n] := numbers ts | none
  let skip : Element := if has "Int8Array" ts then .int8
    else if has "Uint8ClampedArray" ts then .clamped else .uint8
  let m := if has "toHex" ts then Format.hex else .base64
  return ⟨m,n,skip⟩

end Read

def lex := BufferSlots.lex

def parse (ts : Tokens) : Option Program := do
  let p ← Read.candidate ts
  let [] ← Uint8Guard.Read.consume false (Read.terms p) ts | none
  return p

theorem parsed (hit : parse ts = some p) : ts.map Runtime.Token.lexeme = Read.terms p := by
  rw [parse] at hit
  obtain ⟨q,_,rest⟩ := GeneratorMeta.unpack hit
  obtain ⟨suffix,consumed,done⟩ := GeneratorMeta.unpack rest
  cases suffix with
  | cons => cases done
  | nil =>
    have eq : some q = some p := done
    cases eq
    have seen := Uint8Guard.Read.consumed consumed
    rw [List.map_nil,List.append_nil] at seen
    exact seen

end JsProof.Test262.Uint8Brand
