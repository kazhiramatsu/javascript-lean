import Test262TypedDefineSyntax

/-!
Read the source straight through, including identities of data and
accessor variables, named symbols, helper calls, assertion arguments,
the key-loop parameter and exact factory exclusion requests.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedDefine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot Classified Sample Prepared)
open TypedArraySetup (Request Built tracks factories)
open KeyedTable.Read (take word datum text Reader Atom)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding family same finish)
open TypedWindow (Environment)
open DescriptorScripts (Probe)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

namespace Read

def bool (b : Bool) := Atom.word (if b then "true" else "false")

def keyOf : Name → KeyedTable.Read.Atom
  | .foo => .str (ascii "foo")
  | .bar => .str (ascii "bar")
  | .first => .word "s1"
  | .second => .word "s2"
  | .indexLabel => .word "s"
  | .bound => .word "key"

def check : Probe → String
  | .writable yes => if yes then "verifyWritable" else "verifyNotWritable"
  | .enumerable yes => if yes then "verifyEnumerable" else "verifyNotEnumerable"
  | .configurable yes => if yes then "verifyConfigurable" else "verifyNotConfigurable"
  | .equal => "verifyEqualTo"

def literal (big : Bool) (n : Nat) : KeyedTable.Read.Atom :=
  if big then .bigint (.ofNat n) else .decimal n

def note (dynamic : Bool) (t : Tokens) : Option Tokens := do
  if let some t := take [.rp,.semi] t then return t
  let (_,t) ← text (← take [.comma] t)
  if dynamic then
    if let some t := take [.plus,.word "key",.plus] t then
      let (_,t) ← text t
      return ← take [.rp,.semi] t
  take [.rp,.semi] t

def test (s : Style) (expression : Parts) (answer : KeyedTable.Read.Atom) (t : Tokens) : Option Tokens := do
  note s.loop (← take (same ++ expression ++ [.comma,answer]) t)

def emptyFn : Parts := [.word "function",.lp,.rp,.lc,.rc]

def functions (first : Bool) : Parts :=
  let getter := binding "fnget" ++ emptyFn ++ [.semi]
  let setter := binding "fnset" ++ emptyFn ++ [.semi]
  if first then getter ++ setter else setter ++ getter

def sym : Name → Parts
  | .first => binding "s1" ++ [.word "Symbol",.lp,.str (ascii "foo"),.rp,.semi]
  | .second => binding "s2" ++ [.word "Symbol",.lp,.str (ascii "bar"),.rp,.semi]
  | .indexLabel => binding "s" ++ [.word "Symbol",.lp,.str (ascii "1"),.rp,.semi]
  | _ => []

def fields (inline : Bool) (visible : Bool) (config : Option Bool) : Parts :=
  [.lc,.word "get",.colon] ++ (if inline then emptyFn else [.word "fnget"]) ++
  [.comma,.word "set",.colon] ++ (if inline then emptyFn else [.word "fnset"]) ++
  [.comma,.word "enumerable",.colon,bool visible] ++
    (match config with
    | none => []
    | some b => [.comma,.word "configurable",.colon,bool b]) ++ [.rc]

def attr : Attr → Parts
  | .data => [.lc,.word "value",.colon,.decimal 42,.rc]
  | .configurable => [.lc,.word "value",.colon,.decimal 42,.comma,.word "configurable",
      .colon,.word "true",.rc]
  | .linked => [.word "dataDesc"]
  | .both => [.word "acDesc"]
  | .anonymous => fields true false (some true)
  | .methods => fields false false (some true)
  | .permanent => fields false false (some false)
  | .enumerable => fields false true none

def descriptor (s : Style) (name : Name) (reflect : Bool) : Parts :=
  [.word (if reflect then "Reflect" else "Object"),.dot,.word "getOwnPropertyDescriptor",
    .lp,.word s.variable,.comma,keyOf name,.rp]

def member (s : Style) (name : Name) : Parts :=
  [.word s.variable] ++ (match name with
    | .foo => [.dot,.word "foo"]
    | .bar => [.dot,.word "bar"]
    | _ => [.lb,keyOf name,.rb])

def read (s : Style) (big : Bool) (t : Tokens) : Action → Option Tokens
  | .functions order => take (functions order) t
  | .symbol n => take (sym n) t
  | .put n => take (member s n ++ [.eq,.word "true",.semi]) t
  | .close => take [.word "Object",.dot,.word "preventExtensions",.lp,.word s.variable,.rp,.semi] t
  | .define n d b => test s ([.word "Reflect",.dot,.word "defineProperty",.lp,
      .word s.variable,.comma,keyOf n,.comma] ++ attr d ++ [.rp]) (bool b) t
  | .value n => test s (member s n) (literal (s.loop && big) 42) t
  | .check n op => take [.word (check op),.lp,.word s.variable,.comma,keyOf n,.rp,.semi] t
  | .absent n reflect => test s (descriptor s n reflect) (.word "undefined") t
  | .descriptor n => take (binding "desc" ++ descriptor s n false ++ [.semi]) t
  | .pair => do
    let t ← test s [.word "desc",.dot,.word "get"] (.word "fnget") t
    test s [.word "desc",.dot,.word "set"] (.word "fnset") t
  | .enumerable => test s [.word "desc",.dot,.word "enumerable"] (.word "true") t
  | .firstMissing => test s [.word s.variable,.lb,.decimal 0,.rb] (.word "undefined") t
  | .emptyLength => test s [.word s.variable,.dot,.word "length"] (.decimal 0) t

def sample (big : Bool) (t : Tokens) (s : Style) : Option Tokens := do
  let args : Parts := if s.loop then [.decimal 0]
    else [.lb,literal big 42,.comma,literal big 43,.rb]
  let t ← take (binding s.variable ++ [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp] ++
    args ++ [.rp,.rp,.semi]) t
  s.steps.foldlM (read s big) t

def endFixed := take [.rc,.comma,.word "null",.comma,.word "null",.comma,.lb,
  .str (ascii "resizable"),.rb,.rp,.semi]

def standalone (k : Family) (t : Tokens) (s : Style) : Option Program := do
  let t ← sample (decide (k = .big)) t s
  let [] ← (if s.onlyFixed then endFixed t else TypedSpecies.Read.endAll t) | none
  return ⟨k,s⟩

def candidates : Area → List Style
  | .ordinary => [.basic,.symbols,.redefine]
  | .closed => [.absent,.closedSymbols]
  | .numeric => []

def keyList : Parts :=
  binding "keys" ++ [.lb] ++ (labels.map (fun s => Atom.str (ascii s))).intersperse .comma ++
  [.rb,.semi]

def data (big : Bool) : Parts :=
  binding "dataDesc" ++ [.lc,.word "value",.colon,literal big 42,.comma,.word "writable",
    .colon,.word "true",.comma,.word "configurable",.colon,.word "true",.rc,.semi]

def callback : Parts := [.word "keys",.dot,.word "forEach",.lp,.word "function",.lp,
    .word "key",.rp,.lc]

def loop (t : Tokens) : Option Program := do
  let t ← take keyList t
  let (big,t) := match take (data false) t with
    | none => (true,t)
    | some t => (false,t)
  let t ← take (functions false ++ binding "acDesc" ++ fields false true (some false) ++ [.semi]) t
  let (k,t) ← family t
  guard (big = decide (k = .big))
  let t ← take (callback ++ (if big then data true else [])) t
  let t ← loopStyles.foldlM (sample big) t
  let [] ← endFixed (← take [.rc,.rp,.semi] t) | none
  return ⟨k,.namedData⟩

end Read

def parse (area : Area) (t : Tokens) : Option Program := do
  if area = .numeric then return ← Read.loop t
  let (k,t) ← family t
  (Read.candidates area).findSome? (Read.standalone k t)
end JsProof.Test262.TypedDefine
