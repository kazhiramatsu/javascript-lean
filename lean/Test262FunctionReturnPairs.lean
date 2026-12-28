import Test262FunctionReturnString

/-!
Pair-valued constructor arguments, early exits, object overrides and returning higher-order functions. Operator position and brace-sensitive ASI distinguish the increment and string-concatenation forms.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionReturn
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken numberToken)
open FunctionNew.Read (Reader L dot guardEnd rejectIf failure declare)
open FunctionNew (Form)
open GeneratorMeta (ascii)
open ForInGuard (ne)

namespace Read

def textAssign (x : String) : Reader Values.Text := fun ts => do
  let (v,ts) ← textToken (← take [.word x,.eq] ts)
  pure (v,← take [.semi] ts)

def head (form : Form) (a b obj : String) : Reader (Values.Text × Values.Text) := fun ts => do
  match form with
  | .declaration =>
    let (x,ts) ← FunctionNew.Read.declare a ts
    let (y,ts) ← FunctionNew.Read.declare b ts
    pure ((x,y),← take [.word "function",.word "__func",.lp] ts)
  | .expression =>
    let ts ← take [.word "var",.word a,.comma,.word b,.comma,.word "__func",.comma,
      .word obj,.semi] ts
    let (x,ts) ← textAssign a ts
    let (y,ts) ← textAssign b ts
    pure ((x,y),← take [.word "__func",.eq,.word "function",.lp] ts)

def construct (intro : Bool) (id ctor a b : String) (ts : Tokens) :=
  take ((if intro then [.word "var"] else []) ++ [.word id,.eq,.word "new",.word ctor,.lp,
    .word a,.comma,.word b,.rp,.semi]) ts

def guardField (target name expected : String) (ts : Tokens) :=
  let v := dot target name
  rejectIf (v ++ [ne,.word expected]) (.plus :: v) ts

def datum : Reader Values.Datum
  | ⟨.number n,_⟩::ts => some (.number (.ofNat n),ts)
  | ⟨.word "true",_⟩::ts => some (.flag true,ts)
  | ⟨.word "false",_⟩::ts => some (.flag false,ts)
  | _ => none

def primitive (form : Form) : Reader Program := fun ts => do
  let ((x,y),ts) ← head form "__FOO" "__BAR" "__obj" ts
  let ts ← take [.word "arg",.rp,.lc,.word "this",.dot,.word "foo",.eq,.word "arg",.semi,
    .word "return"] ts
  let (v,ts) ← datum (← tight ts)
  let ts ← take [.semi,.word "this",.dot,.word "bar",.eq,.word "arguments",.lb,.number 1,.rb,
    .semi,.rc,.semi] ts
  let ts ← construct (form == .declaration) "__obj" "__func" "__FOO" "__BAR" ts
  let ts ← guardField "__obj" "foo" "__FOO" ts
  pure (.primitive form x y v,← guardField "__obj" "bar" "undefined" ts)

def firstWrite := take [.word "arg1",.comma,.word "arg2",.rp,.lc,.word "this",.dot,
  .word "first",.eq,.word "arg1",.semi]

def literal (form : Form) : Reader Program := fun ts => do
  let ((x,y),ts) ← head form "__FRST" "__SCND" "__obj__" ts
  let ts ← take [.word "var",.word "__obj",.eq,.lc,.word "second",.colon,.word "arg2",.rc,
    .semi,.word "return"] (← firstWrite ts)
  let ts ← take [.word "__obj",.semi,.rc,.semi] (← tight ts)
  let ts ← construct (form == .declaration) "__obj__" "__func" "__FRST" "__SCND" ts
  let ts ← guardField "__obj__" "first" "undefined" ts
  pure (.literal form x y,← guardField "__obj__" "second" "__SCND" ts)

def maker : Reader Escape.Maker := fun ts => do
  if let some ts := take [.word "var",.word "__gunc",.eq,.word "function",.lp,.word "arg",
      .rp,.lc,.word "return"] ts then
    let ts ← take [.word "arg",.addEq] (← tight ts)
    let (suffix,ts) ← textToken ts
    pure (.expression suffix,← take [.rc,.semi] (← AsyncFromSync.finish ts))
  else if let some ts := compileStmt ts then pure (.dynamic,ts)
  else pure (.declaration,ts)

def declaration (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "function",.word "__gunc",.lp,.word "arg",.rp,.lc,.word "return"] ts
  let ts ← take [.increment,.word "arg"] (← tight ts)
  take [.rc,.semi] (← AsyncFromSync.finish ts)

def callable : Reader Program := fun ts => do
  let (x,ts) ← FunctionNew.Read.declare "__FRST" ts
  let (y,ts) ← FunctionNew.Read.declare "__SCND" ts
  let ts ← firstWrite (← take [.word "var",.word "__func",.eq,.word "function",.lp] ts)
  let (k,ts) ← maker ts
  let ts ← take [.word "__gunc",.dot,.word "prop",.eq,.word "arg2",.semi,.word "return"] ts
  let ts ← take [.word "__gunc",.semi] (← tight ts)
  let ts ← if k.before then declaration ts else some ts
  let ts ← construct true "__instance" "__func" "__FRST" "__SCND" (← take [.rc,.semi] ts)
  let ts ← guardField "__instance" "first" "undefined" ts
  let ts ← guardField "__instance" "prop" "__SCND" ts
  let ts ← take [.word "if",.lp,.word "__instance",.lp] ts
  let diag := fun x => [Lexeme.plus,.word "__instance",.lp,x,.rp]
  match k with
  | .expression suffix =>
    let (s,ts) ← textToken ts
    let (t,ts) ← textToken (← take [.rp,ne] ts)
    pure (.append x y suffix s t,← guardEnd (diag (.str s)) ts)
  | _ =>
    let (t,ts) ← numberToken (← take [.number 1,.rp,ne] ts)
    pure (.step (!k.before) x y t,← guardEnd (diag (.number 1)) ts)

def identity (nested : Bool) : Reader Program := fun ts => do
  let id := if nested then "__ROBOT" else "__JEDI"
  let (v,ts) ← FunctionNew.Read.declare id ts
  let ts ← take [.word "function",.word "__FUNC",.lp,.rp,.lc,.word "function",.word "__GUNC",
    .lp,.rp,.lc,.word "return"] ts
  let ts ← take [.word "arguments",.lb,.number 0,.rb,.semi,.rc,.semi] (← tight ts)
  let ts ← if nested then do
      let ts ← take [.word "function",.word "__HUNC",.lp,.rp,.lc,.word "return"] ts
      take [.word "__GUNC",.semi,.rc,.semi] (← tight ts)
    else pure ts
  let ts ← take [.word (if nested then "__HUNC" else "__GUNC"),.semi,.rc,.semi]
    (← tight (← take [.word "return"] ts))
  let calls : L := if nested then [.lp,.rp] else []
  let call : L := [.word "__FUNC",.lp,.rp] ++ calls ++ [.lp,.word id,.rp]
  pure (.identity nested v,← rejectIf (call ++ [ne,.word id]) (.plus :: call) ts)

end Read

end JsProof.Test262.FunctionReturn
