import Test262Uint8GuardProgram

/-!
Closed grammar for the actual methods, trap bodies and assertion operands. The constructor label of target.setFromHex differs from the corresponding prototype-path label.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Guard
open JsProof.Values JsProof.Objects

open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Test262.Uint8Store.Read (Parts str allocate same)
namespace Read

def data : List Nat → Parts
  | [] => []
  | [x] => [.number x]
  | x::xs => [.number x,.comma] ++ data xs

def letVar (name : String) : Parts := [.word "var",.word name,.eq]

def newView (name : String) (init : Parts) :=
  letVar name ++ allocate ++ init ++ [.rp,.semi]

def typed (m : Method) (n : Nat) :=
  if m.factory then [] else newView "target" [.number n]

def invoke (name : String) (m : Method) (args : Parts) : Parts :=
  [.word (if m.factory then "Uint8Array" else name),.dot,.word m.key,.lp] ++ args ++ [.rp,.semi]

def throws (body : Parts) : Parts :=
  [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc] ++ body ++ [.rc,.rp,.semi]

def assertion (name : String) (value : Nat) : Parts :=
  same ++ [.word name,.comma,.number value,.rp,.semi]

def statement (m : Method) (n : Nat) : Parts :=
  let path := [.word "Uint8Array"] ++
    (if m.factory then [] else [.dot,.word "prototype"]) ++ [.dot,.word m.key]
  let base := if m = .setFromHex then "target"
    else if m.factory then "Uint8Array" else "Uint8Array.prototype"
  let msg := base ++ "." ++ m.key ++ " is not a constructor"
  let helper := [.word "assert",.lp,.bang,.word "isConstructor",.lp] ++ path ++
    [.rp,.comma,str msg,.rp,.semi]
  let setup := if m.decoding then [] else newView "uint8Array" [.number n]
  let init := if m.decoding then typed m n else []
  let args := if m.decoding then [str ""] else []
  let name := if m.decoding then "target" else "uint8Array"
  helper ++ setup ++ throws (init ++ [.word "new"] ++ invoke name m args)

def reset (name : String) := letVar name ++ [.number 0,.semi]
def step (name : String) : Parts := [.word name,.addEq,.number 1,.semi]

def raise (label : String) : Parts :=
  [.word "throw",.word "new",.word "Test262Error",.lp,str label,.rp,.semi]

def getter (name slot : String) (body : Parts) : Parts :=
  [.word "Object",.dot,.word "defineProperty",.lp,.word name,.comma,str slot,.comma,.lc,
    .word "get",.colon,.word "function",.lp,.rp,.lc] ++ body ++ [.rc,.rc,.rp,.semi]

def trap (slot : String) : Parts :=
  getter "touchyOptions" slot (step "optionAccesses" ++ raise (slot ++ " accessed"))

def empty (name : String) := letVar name ++ [.lc,.rc,.semi]

def nonString (m : Method) (n : Nat) :=
  let make (tail : Parts) :=
    throws (typed m n ++ invoke "target" m ([.word "throwyToString"] ++ tail)) ++
    assertion "toStringCalls" 0
  let poison := letVar "throwyToString" ++
    [.lc,.word "toString",.colon,.word "function",.lp,.rp,.lc] ++ step "toStringCalls" ++
    raise "toString called" ++ [.rc,.rc,.semi]
  let withOptions := reset "optionAccesses" ++ empty "touchyOptions" ++
    trap "alphabet" ++ trap "lastChunkHandling" ++
    make [.comma,.word "touchyOptions"] ++ assertion "optionAccesses" 0
  reset "toStringCalls" ++ poison ++ make [] ++ if m.base64 then withOptions else []

def detach (name : String) : Parts :=
  [.word "$DETACHBUFFER",.lp,.word name,.dot,.word "buffer",.rp,.semi]

def options (name recv : String) (inside : Bool) : Parts :=
  reset "getterCalls" ++ empty name ++ getter name "alphabet"
    (step "getterCalls" ++ (if inside then detach recv else []) ++
      [.word "return",str "base64",.semi])

def transfer (m : Method) (seed : List Nat) (arg : Text) : Parts :=
  let init (name : String) :=
    let args := if m.decoding then [Lexeme.lb] ++ data seed ++ [.rb] else [.number seed.length]
    newView name args
  let noOpt (name : String) := init name ++ detach name ++
    throws (invoke name m (if m.decoding then [.str arg] else []))
  let check (name opt : String) (inside : Bool) :=
    let args := if m.decoding then [Lexeme.str arg,.comma] else []
    let create := if m.decoding then [] else init name
    let delayed := if m.decoding then init name else []
    create ++ (if inside then [] else detach name) ++ options opt name inside ++
      delayed ++ throws (invoke name m (args ++ [.word opt])) ++ assertion "getterCalls" 1
  match m with
  | .setFromBase64 => noOpt "target" ++ check "target" "targetDetachingOptions" true
  | .toBase64 => check "array" "receiverDetachingOptions" true ++
    check "detached" "sideEffectingOptions" false
  | _ => noOpt (if m.decoding then "target" else "array")

def terms : Program → Parts
  | .construct m n => statement m n
  | .rejectString m n => nonString m n
  | .detached m init s => transfer m init s

end Read

end JsProof.Test262.Uint8Guard
