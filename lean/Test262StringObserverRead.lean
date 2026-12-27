import Test262StringObserverRun

/-! A closed Script with one factory, fresh receiver declarations,
one String method call and two independent observations. The factory
parameters are bound positionally. In particular, neither a callback
return nor its marker is inferred from an expected sequence. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.StringObserver
abbrev lexAll := DataViewNumericScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open Values (Text)
open StringScripts.Parser (Scope endStmt)
open BoxedMethod.Parser (literal)

structure Def where
  log : String
  factory : String
  start : Text
  body : Factory

def slot (label first second name : String) : Option Slot :=
  if name = label then some .name
  else if name = first then some .first
  else if name = second then some .second
  else none

def body (log label first second key : String) : Reader Body
  | .word member :: .colon :: .word "function" :: .lp :: .rp :: .lc ::
    .word lhs :: .word "+=" :: .text marker :: .sign false :: .word rhs :: .semi ::
    .word "return" :: .word name :: .semi :: .rc :: xs => do
    guard (member = key ∧ lhs = log ∧ rhs = label)
    return (⟨marker,← slot label first second name⟩,xs)
  | _ => none

def globals : Reader Def
  | .word "var" :: .word log :: .gt :: .text start :: .semi ::
    .word "function" :: .word factory :: .lp :: .word label :: .comma :: .word first ::
    .comma :: .word second :: .rp :: .lc :: .word "return" :: .lc :: xs => do
    let scope : Scope := {}
    guard (scope.safe log)
    let scope := scope.bind log true
    guard (scope.safe factory)
    let scope := scope.bind factory false
    guard (scope.safe label)
    let scope := scope.bind label false
    guard (scope.safe first)
    guard ((scope.bind first false).safe second)
    let (text,.comma :: tail) ← body log label first second "toString" xs | none
    let (value,.rc :: .semi :: .rc :: rest) ← body log label first second "valueOf" tail | none
    let more := match rest with | .semi :: more => more | _ => rest
    return (⟨log,factory,start,⟨text,value⟩⟩,more)
  | _ => none

def input : Reader Input
  | .lc :: .rc :: xs => some (.empty,xs)
  | ts => do
    let (d,tail) ← literal ts
    return (.primitive d,tail)

def available (d : Def) (names : List String) (id : String) :=
  Realm.scriptIdentifier id && id != d.log && id != d.factory && !names.contains id

def decl (d : Def) (names : List String) : Reader Decl
  | .word "var" :: .word id :: .gt :: .word maker :: .lp :: .text name :: .comma :: xs => do
    guard (available d names id ∧ maker = d.factory)
    let (first,.comma :: rest) ← input xs | none
    let (second,.rp :: .semi :: tail) ← input rest | none
    return (⟨id,name,first,second⟩,tail)
  | _ => none

def declarations (d : Def) : Nat → List String → Reader (List Decl × List String)
  | 0,_,_ => none
  | n+1,names,ts => do
    if let some (x,tail) := decl d names ts then
      let ((rest,ids),last) ← declarations d n (x.localName :: names) tail
      return ((x :: rest,ids),last)
    return (([],names),ts)

def arguments (names : List String) : Reader (List String)
  | .rp :: rest => some ([],rest)
  | .comma :: .word name :: tail => do
    guard (names.contains name)
    let (more,rest) ← arguments names tail
    return (name :: more,rest)
  | _ => none

def applyMethod (d : Def) (ds : List Decl) (names : List String) : Reader (String × Call)
  | .word "var" :: .word result :: .gt :: .word "String" :: .dot :: .word "prototype" ::
    .dot :: .word method :: .dot :: .word "call" :: .lp :: .word receiver :: xs => do
    guard (available d names result ∧ names.contains receiver)
    let _ ← StringBuild.method method
    let (args,rest) ← arguments names xs
    return ((result,⟨d.start,d.body,ds,method,receiver,args⟩),← endStmt rest)
  | _ => none

def items : Reader (List Text)
  | .rb :: rest => some ([],rest)
  | .text s :: .rb :: rest => some ([s],rest)
  | .text s :: .comma :: xs => do
    let (more,tail) ← items xs
    return (s :: more,tail)
  | _ => none

def observe (log result : String) : Tokens → Option (Text × Expected)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word actual :: .comma ::
    .text output :: .rp :: .semi :: .word "assert" :: .dot :: .word "sameValue" :: .lp ::
    .word observed :: .comma :: .text start :: .sign false :: .lb :: xs => do
    guard (actual = result ∧ observed = log)
    let (entries,.dot :: .word "join" :: .lp :: .text sep :: .rp :: .comma :: .word msg ::
      .rp :: tail) ← items xs | none
    guard (msg = log)
    let [] ← endStmt tail | none
    return (output,⟨start,entries,sep⟩)
  | _ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let (d,rest) ← Parser.globals (StringScripts.Parser.kinds false ts)
  let ((ds,names),tail) ← Parser.declarations d ts.length [] rest
  let ((name,a),last) ← Parser.applyMethod d ds names tail
  let (value,log) ← Parser.observe d.log name last
  return ⟨a,value,log⟩

end JsProof.Test262.StringObserver
