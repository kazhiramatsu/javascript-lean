import Test262AsyncSourceTextRead
import Test262TargetSuperClass

/-!
Use the lossless scanner to delimit anonymous class expressions with arbitrary nesting in each query. Exclude grouped parentheses and outer trivia, preserving every internal spelling. Both accepted slices occur in the original stream.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassText
open Objects
open Values (Text)
open GeneratorMeta (V key num str flag ascii fn hidden unpack repack)
open JsProof.Test262.Runtime (Lexeme)
open AsyncSourceText (Token Stream Tokens take capture literal stringify)

abbrev lex := AsyncSourceText.lexAll

structure Query where
  slice : Text
  expected : Text
  deriving Lean.ToExpr

structure Program where
  one : Query
  two : Query
  deriving Lean.ToExpr

def before (n : Nat) : List Lexeme :=
  [.word "assert",.dot,.word "sameValue",.lp] ++ List.replicate n .lp

def after (n : Nat) : List Lexeme :=
  List.replicate n .rp ++ [.dot,.word "toString",.lp,.rp,.comma]

def expression : List Lexeme := [.word "class",.lc,.rc]

def query (n : Nat) (ts : Tokens) : Option (Query × Tokens) := do
  let start ← take (before n) ts
  let stop ← take expression start
  let text ← capture start stop
  let (expected,t) ← literal (← take (after n) stop)
  pure (⟨text,expected⟩,← take [.rp,.semi] t)

def parse (s : Stream) : Option Program := do
  let (a,t) ← query 1 s.tokens
  let (b,[]) ← query 2 t | none
  pure ⟨a,b⟩

theorem consumed {ks ts tail} (read : take ks ts = some tail) :
    ∃ prefixTokens, ts = prefixTokens ++ tail := by
  induction ks generalizing ts with
  | nil =>
    cases read
    exact ⟨[],rfl⟩
  | cons k ks ih =>
    cases ts with
    | nil => cases read
    | cons t ts =>
      rw [take] at read
      split at read
      · obtain ⟨pre,rfl⟩ := ih read
        exact ⟨t::pre,rfl⟩
      · cases read

def Located (n : Nat) (ts tail : Tokens) (q : Query) :=
  ∃ start stop j t, take (before n) ts = some start ∧ take expression start = some stop ∧
    capture start stop = some q.slice ∧ take (after n) stop = some j ∧
    literal j = some (q.expected,t) ∧ take [.rp,.semi] t = some tail

theorem query_iff {n ts q t} : query n ts = some (q,t) ↔ Located n ts t q := by
  constructor
  · intro ok
    obtain ⟨_,a,ok⟩ := unpack ok
    obtain ⟨_,b,ok⟩ := unpack ok
    obtain ⟨_,c,ok⟩ := unpack ok
    obtain ⟨_,d,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,e,ok⟩ := unpack ok
    obtain ⟨_,f,eq⟩ := unpack ok
    cases eq
    exact ⟨_,_,_,_,a,b,c,d,e,f⟩
  · rintro ⟨_,_,_,_,a,b,c,d,e,f⟩
    exact repack a (repack b (repack c (repack d (repack e (repack f rfl)))))

theorem Located.consumed {n ts tail q} (ok : Located n ts tail q) :
    ∃ pre, ts = pre ++ tail := by
  obtain ⟨_,_,j,_,a,b,_,d,e,f⟩ := ok
  obtain ⟨p,rfl⟩ := SmClassText.consumed a
  obtain ⟨r,rfl⟩ := SmClassText.consumed b
  obtain ⟨s,rfl⟩ := SmClassText.consumed d
  obtain ⟨u,rfl⟩ := SmClassText.consumed f
  cases j with
  | nil => cases e
  | cons tk tail =>
    obtain ⟨kind,line,leading,raw⟩ := tk
    cases kind <;> cases e
    refine ⟨p ++ r ++ s ++ [⟨.str q.expected,line,leading,raw⟩] ++ u,?_⟩
    simp only [List.append_assoc,List.cons_append,List.nil_append]

def Inside (body slice : Text) := ∃ l r, body = l ++ slice ++ r

theorem Located.bounds {n ts tail q} (ok : Located n ts tail q) (pre : Tokens) (space : Text) :
    Inside (Stream.mk (pre ++ ts) space).render q.slice := by
  obtain ⟨start,stop,_,_,a,_,c,_⟩ := ok
  obtain ⟨openers,rfl⟩ := SmClassText.consumed a
  obtain ⟨first,inner,rfl,raw⟩ := AsyncSourceText.captured c
  refine ⟨pre.flatMap Token.render ++ openers.flatMap Token.render ++ first.leading,
    (Stream.mk stop space).render,?_⟩
  rw [raw]
  simp only [Stream.render,List.flatMap_append,List.flatMap_cons,Token.render,List.append_assoc]

theorem parsed {s p} (ok : parse s = some p) :
    (∃ t, Located 1 s.tokens t p.one ∧ Located 2 t [] p.two) ∧
    Inside s.render p.one.slice ∧ Inside s.render p.two.slice := by
  obtain ⟨⟨a,t⟩,first,ok⟩ := unpack ok
  obtain ⟨⟨b,tail⟩,second,ok⟩ := unpack ok
  cases tail <;> cases ok
  have left := query_iff.mp first
  have right := query_iff.mp second
  have one : Inside s.render a.slice := left.bounds [] s.trailing
  obtain ⟨pre,eq⟩ := left.consumed
  have two := right.bounds pre s.trailing
  rw [← eq] at two
  exact ⟨⟨t,left,right⟩,one,two⟩

end JsProof.Test262.SmClassText
