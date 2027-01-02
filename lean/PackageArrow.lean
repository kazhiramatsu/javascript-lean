import PackageArrowGrammar

/-! Read a complete module declaration prefix after the import and export-list
    stages. Function and arrow bodies have the same first-order operations.
    Lexical this, arguments, async functions and non-function initializers are
    outside this language. All variable initializers create closures only. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

namespace JsProof.Package.Arrow
open Source (Token Tokens Parsed)

private def nameToken : Tokens → Result (Parsed Token)
  | t :: ts => if identifier t.text then .ok (t,ts)
    else reject "invalid-binding" "expected a strict-mode identifier" t.pos
  | [] => unexpected [] "expected a name"

private def params : Nat → Tokens → Result (Parsed (List String))
  | 0, ts => reject "parser-limit" "too many parameters" (ts.head?.map Token.pos)
  | n+1, ts => do
    let (id, rest) ← nameToken ts
    if starts ")" rest then return ([id.text], ← take ")" rest)
    let (more, tail) ← params n (← take "," rest)
    return (id.text :: more, tail)

private def group (n : Nat) (ts : Tokens) : Result (Parsed (List String)) := do
  let rest ← take "(" ts
  if starts ")" rest then return ([], ← take ")" rest)
  params n rest

private def body : Nat → Tokens → Result (Parsed Expr)
  | 0, ts => reject "parser-limit" "too many local declarations" (ts.head?.map Token.pos)
  | n+1, ts => do
    if starts "const" ts then
      let (id, tail) ← nameToken (← take "const" ts)
      let (init, tail) ← expr n 1 (← take "=" tail)
      let (rest, tail) ← body n (← take ";" tail)
      return (.bind id.text id.pos init rest, tail)
    let tail ← take "return" ts
    if tail.head?.any Token.afterLine then unexpected tail "line terminator after return"
    let (e, tail) ← expr n 1 tail
    return (e, ← take "}" (← take ";" tail))

private def arrow (n pos : Nat) (exported : Bool) (ts : Tokens) : Result (Parsed Decl) := do
  let (name, tail) ← nameToken ts
  let tail ← take "=" tail
  let (args, tail) ← if starts "(" tail then group n tail else do
    let (id, rest) ← nameToken tail
    pure ([id.text],rest)
  if tail.head?.any Token.afterLine then unexpected tail "line terminator before =>"
  let tail ← take "=>" tail
  let (e, tail) ← if starts "{" tail then body n (← take "{" tail) else expr n 1 tail
  return (⟨name.text,pos,exported,args,e⟩,tail)

-- The first binding starts at the export or declaration keyword, as in
-- Source. Subsequent declarators of the same statement start at their name.
private def arrows : Nat → Nat → Bool → Tokens → Result (Parsed (List Decl))
  | 0, pos, _, _ => reject "parser-limit" "too many declarators" pos
  | n+1, pos, exported, ts => do
    let (d, tail) ← arrow n pos exported ts
    if starts "," tail then
      let rest ← take "," tail
      let id :: _ := rest | unexpected rest "missing declarator"
      let (more, rest) ← arrows n id.pos exported rest
      return (d :: more, rest)
    return ([d], ← take ";" tail)

private def declaration (n : Nat) (ts : Tokens) : Result (Parsed (List Decl)) := do
  let first :: _ := ts | unexpected ts "expected a declaration"
  let exported := starts "export" ts
  let ts ← if exported then take "export" ts else pure ts
  if starts "var" ts || starts "const" ts then
    return ← arrows n first.pos exported ts.tail
  let (name, ts) ← nameToken (← take "function" ts)
  let (args, ts) ← group n ts
  let (e, ts) ← body n (← take "{" ts)
  return ([⟨name.text,first.pos,exported,args,e⟩],ts)

private def declarations : Nat → Tokens → Result (List Decl)
  | _, [] => .ok []
  | 0, ts => reject "parser-limit" "too many declarations" (ts.head?.map Token.pos)
  | n+1, ts => do
    let (ds, tail) ← declaration n ts
    return ds ++ (← declarations n tail)

private def read (offset : Nat) (input : List Char) : Result (List Decl) := do
  if !input.contains '>' then return ← Source.parseAt offset input
  let ts ← lex input.length offset false [] input
  if ts.isEmpty then reject "empty-module" "expected at least one declaration"
  declarations (4 * ts.length + 8) ts

/-- Local declarations can only occur at the start of a block. Their
    lexical names must be distinct from each other and the parameters. -/
def locals : Expr → List String
  | .bind name _ _ rest => name :: locals rest
  | _ => []

def Unique (ds : List Decl) : Prop :=
  (ds.map Decl.name).Nodup ∧ ∀ d ∈ ds, (d.params ++ locals d.body).Nodup

private def conflict : List Decl → Option Decl
  | [] => none
  | d :: ds => if (∀ x ∈ ds.map Decl.name, d.name ≠ x) ∧ (d.params ++ locals d.body).Nodup
      then conflict ds else some d

/-- The caller supplies original byte positions, after masking line comments
    while retaining line terminators. No semicolon insertion is performed. -/
def parseAt (offset : Nat) (input : List Char) : Result (List Decl) := do
  let ds ← read offset input
  if let some d := conflict ds then
    reject "duplicate-binding" ("repeated declaration or binding in " ++ d.name) d.offset
  return ds

private theorem conflict_iff (ds : List Decl) : conflict ds = none ↔ Unique ds := by
  induction ds with
  | nil => exact ⟨fun _ => ⟨.nil,fun _ h => nomatch h⟩,fun _ => rfl⟩
  | cons d ds ih =>
    rw [conflict]
    split
    · rename_i clean
      constructor
      · intro ok
        obtain ⟨names,body⟩ := ih.mp ok
        refine ⟨List.nodup_cons.mpr ⟨List.forall_mem_ne.mp clean.1,names⟩,?_⟩
        intro f hf
        cases hf with
        | head => exact clean.2
        | tail _ h => exact body f h
      · intro ok
        exact ih.mpr ⟨(List.nodup_cons.mp ok.1).2,fun f h => ok.2 f (.tail _ h)⟩
    · rename_i bad
      exact ⟨fun h => (nomatch h),fun ok =>
        False.elim (bad ⟨List.forall_mem_ne.mpr (List.nodup_cons.mp ok.1).1,ok.2 d (.head _)⟩)⟩

private theorem parsed {offset input ds} : parseAt offset input = .ok ds ↔
    read offset input = .ok ds ∧ Unique ds := by
  rw [parseAt]
  cases read offset input with
  | error err => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
  | ok got =>
    simp only [bind,Except.bind,pure,Except.pure]
    cases hit : conflict got with
    | none =>
      constructor
      · intro eq
        cases eq
        exact ⟨rfl,(conflict_iff _).mp hit⟩
      · exact fun h => h.1
    | some d =>
      constructor
      · intro h; cases h
      · rintro ⟨eq,h⟩
        cases eq
        rw [(conflict_iff _).mpr h] at hit
        cases hit

theorem unique {offset input ds} (h : parseAt offset input = .ok ds) : Unique ds :=
  (parsed.mp h).2

/-- On the old grammar the only additional check is binding uniqueness.
    In particular the resulting AST retains all original byte locations. -/
theorem ordinary {offset input ds} (noArrow : List.contains input '>' = false) :
    parseAt offset input = .ok ds ↔ Source.parseAt offset input = .ok ds ∧ Unique ds := by
  rw [parsed,read,noArrow]
  rfl

/-- The import prefix length is an arbitrary byte offset. Names in a
    concise body keep their positions even in a mixed declaration list. -/
theorem emitted (n : Nat) :
    parseAt n (bytes "var a = (x) => x + 1n;\nexport function f(y){return a(y);}") =
      .ok [⟨"a",n,false,["x"],.bin .add (.var "x" (n+15)) (.lit (.big 1))⟩,
        ⟨"f",n+23,true,["y"],.call "a" (n+51) [.var "y" (n+53)]⟩] := rfl

theorem grouped :
    parseAt 0 (bytes "export const a=()=>true,b=(x,y)=>{const z=x*y;return z;};") =
      .ok [⟨"a",0,true,[],.lit (.boolean true)⟩,
        ⟨"b",24,true,["x","y"],.bind "z" 40 (.bin .mul (.var "x" 42) (.var "y" 44))
          (.var "z" 53)⟩] := rfl

theorem restricted_lines (n : Nat) :
    parseAt n (bytes "const f=(x)\r\n=>x;") =
      reject "unsupported-syntax" "line terminator before =>" (some (n+13)) ∧
    parseAt n (bytes "var f=x=>{return\nx;};") =
      reject "unsupported-syntax" "line terminator after return" (some (n+17)) :=
  ⟨rfl,rfl⟩

theorem rejected :
    (parseAt 0 (bytes "var f=(x,x)=>x;")).isOk = false ∧
    (parseAt 0 (bytes "const f=x=>{const x=1n;return x;};")).isOk = false ∧
    (parseAt 0 (bytes "function f(){return 1n;}var f=x=>x;")).isOk = false ∧
    (parseAt 0 (bytes "var eval=x=>x;")).isOk = false ∧
    (parseAt 0 (bytes "var f=x=>x);")).isOk = false ∧
    (parseAt 0 (bytes "var f=x=>{return x;}};")).isOk = false ∧
    (parseAt 0 (bytes "var f=x=>x\nvar b=y=>y;")).isOk = false ∧
    (parseAt 0 (bytes "var f=x=>x;f(1n);")).isOk = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Package.Arrow
