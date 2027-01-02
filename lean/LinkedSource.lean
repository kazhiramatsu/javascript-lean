import Frontend
import LinkedMap

/-!
Read a closed set of strict modules from exact string triples. Each
unit uses the original declaration and contract grammars. A leading
sequence of static named imports can only request sibling modules.
The driver supplies data, never a list of trusted edges.
-/

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

namespace JsProof.Linked

structure Import where
  file : String
  imported : String
  aliasName : String
  offset : Nat
  deriving Lean.ToExpr, Repr

structure UnitSource where
  file : String
  imports : List Import
  declarations : Program
  mapping : Option Mapping
  deriving Lean.ToExpr, Repr

namespace Reader

abbrev Chars := List Char

def fileChar (c : Char) := idPart c || c == '.' || c == '-'

def fileName (s : String) : Bool :=
  match (bytes s).reverse with
  | 's'::'j'::'m'::'.'::stem | 's'::'j'::'.'::stem => !stem.isEmpty && stem.all fileChar
  | _ => false

def skip (xs : Chars) := xs.dropWhile whitespace

def token (xs : Chars) : String × Chars :=
  let ys := skip xs
  (String.ofList (ys.takeWhile idPart),ys.dropWhile idPart)

def named (xs : Chars) : Result (String × Chars) := do
  let (id,tail) := token xs
  if !identifier id then reject "invalid-import" "expected a named binding"
  return (id,tail)

def bindings : Nat → Chars → Result (List (String × String) × Chars)
  | 0,_ => reject "parser-limit" "too many imported names"
  | n+1,xs => do
    let (id,tail) ← named xs
    let (aliasName,tail) ← match token tail with
      | ("as",rest) => named rest
      | _ => pure (id,tail)
    match skip tail with
    | '}'::rest => return ([(id,aliasName)],rest)
    | ','::rest =>
      let (more,rest) ← bindings n rest
      return ((id,aliasName)::more,rest)
    | _ => reject "invalid-import" "expected a comma or right brace"

def specifier (xs : Chars) : Result (String × Chars) := do
  let quote::'.'::'/'::xs := skip xs | reject "invalid-import" "expected a quoted ./file path"
  if quote != '"' && quote != '\'' then reject "invalid-import" "missing opening quote"
  let file := String.ofList (xs.takeWhile fileChar)
  let close::tail := xs.dropWhile fileChar | reject "invalid-import" "unterminated specifier"
  if close != quote || !fileName file then reject "invalid-import" "expected a sibling .js or .mjs file"
  let ';'::tail := skip tail | reject "invalid-import" "expected a semicolon"
  return (file,tail)

def imports (size : Nat) : Nat → Chars → Result (List Import × Chars)
  | 0,_ => reject "parser-limit" "too many imports"
  | n+1,xs => do
    let (k,tail) := token xs
    if k != "import" then return ([],xs)
    let pos := size - (skip xs).length
    let '{'::tail := skip tail | reject "invalid-import" "expected named imports" pos
    let (names,tail) ← bindings 256 tail
    let ("from",tail) := token tail | reject "invalid-import" "expected from" pos
    let (file,tail) ← specifier tail
    let (more,tail) ← imports size n tail
    return (names.map (fun (id,a) => ⟨file,id,a,pos⟩) ++ more,tail)

private def mapError (msg : String) : Result α := reject "unsupported-map" msg

private def word (k : String) (xs : Chars) : Result Chars := do
  let (s,tail) := token xs
  if s != k then mapError ("expected " ++ k)
  return tail

private def punct (c : Char) (xs : Chars) : Result Chars := do
  let x::tail := skip xs | mapError "incomplete map expression"
  if x != c then mapError ("expected " ++ String.singleton c)
  return tail

private def aliases (size : Nat) (fn param : String) :
    Nat → Chars → Result (List Alias × Chars)
  | 0,_ => reject "parser-limit" "too many callback aliases"
  | n+1,xs => do
    let ("const",tail) := token xs | return ([],xs)
    let offset := size - (skip tail).length
    let (localName,tail) ← named tail
    if localName == fn || localName == param then mapError "shadowed callback binding"
    let tail ← punct '=' tail
    let valueOffset := size - (skip tail).length
    let (init,tail) ← named tail
    let (rest,tail) ← aliases size fn param n (← punct ';' tail)
    return (⟨localName,offset,init,valueOffset⟩::rest,tail)

/-- After a single import the only export returns parameter.map(callback).
An optional prefix of const bindings may copy the imported callback.
Reject line terminators after return, shadowing and trailing statements. -/
private def mapDecl (file : String) (size : Nat) (links : List Import) (xs : Chars)
    (fields : List (String × Contract.Json)) : Result Mapping := do
  let [edge] := links | mapError "expected exactly one imported callback"
  let offset := size - (skip xs).length
  let (fn,tail) ← named (← word "function" (← word "export" xs))
  let (param,tail) ← named (← punct '(' tail)
  let (steps,tail) ← aliases size fn param 256 (← punct '{' (← punct ')' tail))
  let tail ← word "return" tail
  if (tail.takeWhile whitespace).any (fun c => c == '\n' || c == '\r') then
    mapError "line terminator after return"
  let receiver := size - (skip tail).length
  let tail ← punct '(' (← word "map" (← punct '.' (← word param tail)))
  let argument := size - (skip tail).length
  let (target,tail) ← named tail
  let tail ← punct '}' (← punct ';' (← punct ')' tail))
  if !(skip tail).isEmpty then mapError "trailing source"
  if fn == edge.aliasName || param == edge.aliasName || param == fn then
    mapError "ambiguous binding"
  if !Alias.available [edge.aliasName] steps target then
    mapError "expected an initialized, unshadowed callback"
  if fields.length != 7 then mapError "unexpected map contract fields"
  let some (.str moduleName) := fields.lookup "module" | mapError "expected module"
  let some (.str "strict-module") := fields.lookup "mode" | mapError "expected strict-module"
  let some (.str name) := fields.lookup "function" | mapError "expected function"
  let some (.obj [(arg,.str array)]) := fields.lookup "args" | mapError "expected one array parameter"
  let some (.boolean true) := fields.lookup "pre" | reject "open-precondition" fn offset
  let some (.obj [("map",formula)]) := fields.lookup "post" | mapError "expected a map postcondition"
  if moduleName != file || name != fn || arg != param then mapError "source and contract disagree"
  let kind ← match array with
    | "bigint[]" => pure Kind.bigint
    | "boolean[]" => pure Kind.boolean
    | _ => mapError "expected bigint[] or boolean[]"
  -- The element formula has its own binder. Contract.link resolves it
  -- to a positional index before substitution into the unary obligation.
  let decl : Decl := ⟨fn,offset,true,["element"],.var "element" receiver⟩
  let spec : Contract.Entry := ⟨fn,[("element",kind)],.boolean true,.obj [("return",formula)]⟩
  let [f] ← Contract.link [decl] [spec] | mapError "expected one element contract"
  let .ret post := f.post | mapError "expected a result for each element"
  return ⟨fn,offset,param,receiver,edge.aliasName,argument,kind,post,edge.aliasName,steps,target⟩

def unit (file source contract : String) : Result UnitSource := do
  if !fileName file then reject "invalid-module" file
  let (links,tail) ← imports source.utf8ByteSize 256 (bytes source)
  let result := Source.parseAt (source.utf8ByteSize - tail.length) tail
  if let .error d := result then
    let .ok (.obj fields) := Contract.parseJson contract | throw d
    let some (.str "js-lean.map-contract/1") := fields.lookup "schema" | throw d
    let m ← mapDecl file source.utf8ByteSize links tail fields
    return ⟨file,links,[m.point],some m⟩
  let ds ← result
  let locals := links.map Import.aliasName ++ ds.map Decl.name
  if locals.eraseDups.length != locals.length then reject "duplicate-binding" file
  let specs ← Contract.parseAll file contract
  return ⟨file,links,← Contract.link ds specs,none⟩

def row : Contract.Json → Result UnitSource
  | .arr [.str file,.str source,.str spec] => atModule file (unit file source spec)
  | _ => reject "invalid-graph" "expected a file, source and contract triple"

def read (raw : String) : Result (List UnitSource) := do
  let .arr items ← Contract.parseJson raw | reject "invalid-graph" "expected an array"
  if items.isEmpty then reject "empty-graph" "expected an entry module"
  let units ← items.mapM row
  if (units.map UnitSource.file).eraseDups.length != units.length then
    reject "duplicate-module" "names must be unique within a graph"
  return units

end Reader

end JsProof.Linked
