import Test262BranchValue
import Test262EvalResultTransfer

/-!
Decode the actual UTF-16 eval argument and execute the resulting conditional through the direct eval and conditional expression semantics under inherited strictness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BranchSyntaxEval
open Values (Tree Datum Text Number)
open GeneratorMeta (V num ascii flag key str unpack repack)
open Objects (Heap Outcome Object ObjectId)
open Objects.Properties (truthy)
open ObjectBox (World State put Brand)
open ValueChoice (eval Runs eval_iff)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken booleanToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)

/-- The 16th edition WhiteSpace and LineTerminator characters, as UTF-16
code units. U+0085 and U+180E are intentionally absent. -/
def space : Nat → Bool
  | 9 | 11 | 12 | 32 | 160 | 0x1680
  | 0x2000 | 0x2001 | 0x2002 | 0x2003 | 0x2004 | 0x2005
  | 0x2006 | 0x2007 | 0x2008 | 0x2009 | 0x200A
  | 0x202F | 0x205F | 0x3000 | 0xFEFF
  | 10 | 13 | 0x2028 | 0x2029 => true
  | _ => false

def skip : Text → Text
  | [] => []
  | c::cs => if space c then skip cs else c::cs

theorem skip_gap {gap : Text} (ok : gap.all space = true) (rest : Text) :
    skip (gap ++ rest) = skip rest := by
  induction gap with
  | nil => rfl
  | cons c cs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [List.cons_append,skip,ite_eq_left ok.1,ih ok.2]

def boolWord (s : Text) : Option (Bool × Text) :=
  match skip s with
  | 116::114::117::101::t => some (true,t)
  | 102::97::108::115::101::t => some (false,t)
  | _ => none

def word (b : Bool) := if b then ascii "true" else ascii "false"

theorem bool_gap {gap : Text} (ok : gap.all space = true) (b : Bool) (rest : Text) :
    boolWord (gap ++ (word b ++ rest)) = some (b,rest) := by
  rw [boolWord,skip_gap ok]
  cases b <;> rfl

structure Term where
  test : Bool
  yes : Bool
  no : Bool
  deriving Lean.ToExpr

def Term.reply (b : Term) := if b.test then b.yes else b.no

def Term.expression (b : Term) : BranchValue.Branch :=
  ⟨.data (.flag b.test),.data (.flag b.yes),.data (.flag b.no)⟩

def decode (s : Text) : Option Term := do
  let (test,t) ← boolWord s
  let 63::t := skip t | none
  let (yes,t) ← boolWord t
  let 58::t := skip t | none
  let (no,t) ← boolWord t
  guard (skip t = [])
  pure ⟨test,yes,no⟩

def source (x : Term) (a b c d : Text) : Text :=
  word x.test ++ (a ++ (63 :: (b ++ (word x.yes ++
    (c ++ (58 :: (d ++ word x.no)))))))

theorem read_gaps (x : Term) {a b c d : Text}
    (ga : a.all space = true) (gb : b.all space = true)
    (gc : c.all space = true) (gd : d.all space = true) :
    decode (source x a b c d) = some x := by
  have startWord (v : Bool) (tail : Text) : boolWord (word v ++ tail) = some (v,tail) :=
    bool_gap (gap := []) rfl v tail
  have endWord : boolWord (d ++ word x.no) = some (x.no,[]) := by
    have done := bool_gap gd x.no []
    rw [List.append_nil] at done
    exact done
  unfold decode source
  refine repack (startWord _ _) ?_
  dsimp only
  rw [skip_gap ga]
  change (boolWord (b ++ (word x.yes ++ _)) >>= _) = _
  refine repack (bool_gap gb _ _) ?_
  dsimp only
  rw [skip_gap gc]
  change (boolWord (d ++ word x.no) >>= _) = _
  exact repack endWord (repack (permit rfl) rfl)

def parseText (s : Text) : Option (EvalResult.Decoded Term) :=
  match decode s with
  | some b => some (.body false b)
  | none => none

def interpret (direct strict : Bool) (b : Term) (h : World) :
    Option (EvalResult.Completion × World) := do
  guard direct
  let (.normal v,t) ← eval (BranchValue.read strict) b.expression.tree h | none
  pure (.normal v,t)

def engine : EvalResult.Engine Term World := ⟨parseText,interpret⟩

theorem evaluated (strict : Bool) (b : Term) (h : World) :
    interpret true strict b h = some (.normal (flag b.reply),h) := by
  rw [interpret]
  refine repack (permit rfl) ?_
  refine repack (BranchValue.choice strict h b.expression) ?_
  obtain ⟨c,y,n⟩ := b
  cases c <;> rfl

theorem no_gate (caller : Bool) (s : Text) (h : World) :
    EvalResult.perform engine false ⟨caller,true⟩ (.primitive (.text s)) h = none := rfl

theorem complete {s : Text} {x : Term} (ok : decode s = some x)
    (caller : Bool) (h : World) :
    EvalResult.Performs engine true ⟨caller,true⟩ (.primitive (.text s)) h
      (.normal (flag x.reply)) h := by
  have parsed : engine.parse s = some (.body false x) := by
    change parseText s = _
    rw [parseText,ok]
  exact EvalResult.Performs.complete (site := ⟨caller,true⟩)
    (arg := .primitive (.text s)) (s := h) (c := .normal (flag x.reply))
    rfl rfl parsed (evaluated _ x h)

theorem any_gaps (x : Term) {a b c d : Text}
    (ga : a.all space = true) (gb : b.all space = true)
    (gc : c.all space = true) (gd : d.all space = true) (caller : Bool) (h : World) :
    EvalResult.perform engine true ⟨caller,true⟩ (.primitive (.text (source x a b c d))) h =
      some (.normal (flag x.reply),h) :=
  EvalResult.perform_iff.mpr (complete (read_gaps x ga gb gc gd) caller h)

end JsProof.Test262.BranchSyntaxEval
