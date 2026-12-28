import Test262LetLinePost
import Test262AsyncFromSyncSyntax

/-!
NoStrict only. let is an IdentifierReference in the Statement position. A block or a second identifier cannot extend this expression and must be preceded by a line terminator. A bracket is never accepted here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LetLine
open JsProof.Test262.Runtime (Token Tokens Lexeme)
open AsyncFromSync (take)
open GeneratorMeta (unpack repack)

def lex := AsyncFromSync.lexAll

def afterLet : Tokens → Option (Rest × Tokens)
  | ⟨.lc,true⟩::⟨.rc,_⟩::ts => some (.empty,ts)
  | ⟨.word "x",true⟩::⟨.eq,_⟩::⟨.number n,_⟩::⟨.semi,_⟩::ts => some (.write n,ts)
  | _ => none

theorem inserted {ts part tail} (ok : afterLet ts = some (part,tail)) :
    ∃ t us, ts = t::us ∧ t.line = true ∧
      ((t.lexeme = .lc ∧ part = .empty) ∨ (t.lexeme = .word "x" ∧ ∃ n, part = .write n)) := by
  unfold afterLet at ok
  split at ok
  · cases ok
    exact ⟨_,_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  · cases ok
    exact ⟨_,_,rfl,rfl,.inr ⟨rfl,_,rfl⟩⟩
  · cases ok

def before (enclosed : Bool) : List Lexeme :=
  [.word "if",.lp,.word "false",.rp] ++
    (if enclosed then [.lc,.word "L",.colon] else []) ++ [.word "let"]

def rest (enclosed : Bool) (ts : Tokens) : Option Program := do
  let (part,tail) ← afterLet (← take (before enclosed) ts)
  let [] ← take (if enclosed then [.rc] else []) tail | none
  pure ⟨enclosed,part⟩

def parse (ts : Tokens) := rest false ts <|> rest true ts

theorem boundary {label ts p} (ok : rest label ts = some p) :
    p.enclosed = label ∧ ∃ t us tail, take (before label) ts = some (t::us) ∧
      t.line = true ∧ (t.lexeme = .lc ∨ t.lexeme = .word "x") ∧
      afterLet (t::us) = some (p.rest,tail) ∧
      take (if label then [.rc] else []) tail = some [] := by
  obtain ⟨ts',head,ok⟩ := unpack ok
  obtain ⟨⟨part,tail⟩,middle,ok⟩ := unpack ok
  obtain ⟨endTokens,last,done⟩ := unpack ok
  cases endTokens <;> cases done
  obtain ⟨t,us,rfl,line,which⟩ := inserted middle
  exact ⟨rfl,t,us,tail,head,line,which.imp And.left And.left,middle,last⟩

theorem selected {ts p} (ok : parse ts = some p) :
    rest p.enclosed ts = some p := by
  unfold parse at ok
  cases eq : rest false ts with
  | none =>
    rw [eq] at ok
    have hit : rest true ts = some p := ok
    rw [(boundary hit).1]
    exact hit
  | some q =>
    rw [eq] at ok
    cases (show some q = some p from ok)
    rw [(boundary eq).1]
    exact eq

def Pass (strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨mode,ts,p,toks,parsed,result⟩ := ok
  exact ⟨mode,ts,p,toks,parsed,check_iff.mpr result⟩

theorem no_strict (src) : ¬Pass true src := fun h => nomatch h.1

end JsProof.Test262.LetLine
