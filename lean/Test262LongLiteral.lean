import Test262BinaryBlock

/-!
Share the decoded value of two identical plain single-quoted literals.
The suffix, lookahead and initial line bit are part of each scan. Chunk
boundaries never reach the parser or the program's observable result.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BinaryScript.LongLiteral
open Values Objects
open JsProof.Test262.Runtime (Input)
open GeneratorMeta (V flag)

def plainByte (c : Char) : Bool :=
  decide (c.toNat < 128) && !(c == '\\') && !(c == '\n' || c == '\r') && decide (c ≠ '\'')

-- Compare functions, so that even the final byte of a proposed piece
-- is checked against every possible continuation. The kernel reduces
-- the existing decoder directly. This uses no function extensionality.
abbrev Decode := Bool × (Input → Option (Text × Nat))

def actual (c : Char) : Decode := (plainByte c,Text.chunk c)
def expected (c : Char) : Decode := (true,fun _ => some ([c.toNat],0))

def Plain (s : String) : Prop := (bytes s).map actual = (bytes s).map expected

theorem append {a b} (ha : Plain a) (hb : Plain b) : Plain (a ++ b) := by
  unfold Plain at *
  rw [Block.bytes_append, List.map_append, List.map_append, ha, hb]

private theorem characters {cs : Input} (safe : cs.map actual = cs.map expected) (tail : Input) :
    Text.Characters '\'' (cs ++ '\'' :: tail) (cs.map Char.toNat) tail := by
  induction cs with
  | nil => exact .close
  | cons c cs ih =>
    obtain ⟨head,rest⟩ := List.cons.inj safe
    have valid : plainByte c = true := congrArg Prod.fst head
    have ne : c ≠ '\'' := of_decide_eq_true ((Bool.and_eq_true ..).mp valid).2
    have one : Text.chunk c (cs ++ '\'' :: tail) = some ([c.toNat],0) :=
      congrFun (congrArg Prod.snd head) _
    exact .step ne one (ih rest)

def units (s : String) : Text := (bytes s).map Char.toNat

theorem token {s} (clean : Plain s) (line : Bool) (tail : Input) :
    Lex.read line '\'' (bytes s ++ '\'' :: tail) = some (.symbol (.str (units s)),tail) := by
  have q : Text.quoted '\'' (bytes s ++ '\'' :: tail) = some (units s,tail) :=
    Text.quoted_iff.mpr ⟨Or.inl rfl,characters clean tail⟩
  change (do
    let (text, rest) ← Text.quoted '\'' (bytes s ++ '\'' :: tail)
    return (Runtime.Lex.Part.symbol (.str text),rest)) = _
  rw [q]
  rfl

structure Prefix where
  source : String
  ticks : Nat
  tokens : Tokens
  line : Bool
  deriving Lean.ToExpr

def Verified (p : Prefix) : Prop :=
  (fun cs : Input => Block.scan p.ticks false (bytes p.source ++ '\'' :: cs)) =
    (fun cs => some (p.tokens,p.line,'\'' :: cs))

def splice (p : Prefix) (s tail : String) : String :=
  p.source ++ ("'" ++ (s ++ ("'" ++ tail)))

def insert (p : Prefix) (v : Text) (rest : Tokens) : Tokens :=
  p.tokens ++ ⟨.str v,p.line⟩ :: rest

theorem scan {p s tail ts} (ok : Verified p) (clean : Plain s)
    (rest : Lex.Scanned false (bytes tail) ts) :
    Lex.Scanned false (bytes (splice p s tail)) (insert p (units s) ts) := by
  simp only [splice, Block.bytes_append]
  exact Block.combine (congrFun ok (bytes s ++ '\'' :: bytes tail))
    (.step (token clean p.line (bytes tail)) rest)

def program (x : String) (message : Expr) (v : Text) : Program :=
  [.declare x (some (.literal (.primitive (.text v)))),
   .rejectIf (.binary (.equal true true) (.name x) (.literal (.primitive (.text v)))) message]

theorem execute (strict : Bool) (x : String) (message : Expr) (v : Text) (h : World) :
    Runs strict (program x message v) h (put h x (.primitive (.text v))) := by
  refine .next ⟨.primitive (.text v),h,rfl,rfl⟩ (.next ⟨flag false,?_,rfl⟩ .done)
  have same : ObjectBox.strict (.primitive (.text v)) (.primitive (.text v)) = true :=
    decide_eq_true (Eq.refl (Objects.Value.primitive (.text v)))
  rw [evaluate, binary, evaluate, reference, reads_back]
  change done _ (flag (ObjectBox.strict (.primitive (.text v)) (.primitive (.text v)) != true)) = _
  rw [same]
  rfl

def Parses (strict : Bool) (a b : Prefix) (tail : Tokens) (x : String) (message : Expr) : Prop :=
  (fun v => parse strict (insert a v (insert b v tail))) =
    (fun v => some (program x message v))

theorem pass {strict src header body a b s tail ts x message}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (join : body = splice a s (splice b s tail)) (first : Verified a) (second : Verified b)
    (clean : Plain s) (suffix : lexAll tail = .ok ts) (syntaxOk : Parses strict a b ts x message) :
    Pass strict (script strict src) := by
  refine ⟨header,body,_,program x message (units s),congrArg (script strict) bind,comment,
    ?_,parsed (congrFun syntaxOk (units s)),rfl,_,execute strict x message (units s) _⟩
  rw [join]
  exact scan first clean (scan second clean (lexed suffix))

end JsProof.Test262.BinaryScript.LongLiteral
