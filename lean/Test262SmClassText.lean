import Test262SmClassTextRead

/-!
HostHasSourceTextAvailable is required for the exact display route. Each query creates a fresh class constructor, obtains Function.prototype.toString from its parent, and compares the result with the string literal in that assertion.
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

open FunctionNew (Store deny)

def parent := FunctionNew.functionParent.put (key "toString") (.data (.object 4) true false true)
def method := fn 1 "toString" 0
def start := ((FunctionNew.start.setNode 1 parent).allocate method).2

def Ready (h : Store) := h.node 1 = some parent ∧ h.node 4 = some method
theorem initial : Ready start := ⟨rfl,rfl⟩
def next (h : Store) := TargetSuper.fresh TargetSuper.origin "" 0 h
def id (h : Store) := h.nodes.length + 1

theorem Ready.after {h} (ok : Ready h) : Ready (next h) := by
  have keep := (TargetSuper.materialized TargetSuper.origin "" 0 h).2.2.2.2
  exact ⟨keep _ _ ok.1,keep _ _ ok.2⟩

def reflect (available : Bool) (q : Query) : Option Text :=
  if available then stringify (.literal q.slice) else none

theorem hidden (q) : reflect false q = none := rfl

theorem text_iff {q : Query} : reflect true q = some q.expected ↔ q.slice = q.expected :=
  Option.some.injEq _ _ |>.to_iff

structure Observed (h : Store) (q : Query) : Prop where
  newClass : h.node (id h) = none
  pair : (next h).node h.nodes.length = some (TargetSuper.proto (some 0) (id h))
  constructor : (next h).node (id h) = some (TargetSuper.constructor "" 0 1 h.nodes.length)
  methodSlot : (next h).node 4 = some method
  inherited : Get deny (next h) (id h) (key "toString") (.object (id h)) 2
    (.normal (.object 4),next h)
  returned : reflect true q = some q.expected

theorem observed_iff {h q} (ok : Ready h) :
    Observed h q ↔ q.slice = q.expected := by
  constructor
  · exact fun r => text_iff.mp r.returned
  · intro eq
    obtain ⟨_,fresh,p,c,_⟩ := TargetSuper.materialized TargetSuper.origin "" 0 h
    refine ⟨fresh,p,c,ok.after.2,?_,text_iff.mpr eq⟩
    exact ⟨_,.parent c rfl rfl (.own ok.after.1 rfl),.data⟩

def approved (p : Program) :=
  Text.equal p.one.slice p.one.expected && Text.equal p.two.slice p.two.expected

def Runs (p : Program) := Observed start p.one ∧ Observed (next start) p.two

theorem approved_iff {p} : approved p = true ↔ Runs p :=
  Bool.and_eq_true_iff.trans (and_congr
    (Text.equal_iff.trans (observed_iff initial).symm)
    (Text.equal_iff.trans (observed_iff initial.after).symm))

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩


theorem Pass.source {effective strict} (ok : Pass strict effective) :
    ∃ header body s p, effective = script strict (header ++ body) ∧ headerOK header = true ∧
      Negative.ascii (bytes body) = true ∧ AsyncSourceText.Scanned false (bytes body) s ∧
      s.render = (bytes body).map Char.toNat ∧ parse s = some p ∧
      (∃ t, Located 1 s.tokens t p.one ∧ Located 2 t [] p.two) ∧
      Inside s.render p.one.expected ∧ Inside s.render p.two.expected ∧
      Runs p ∧ id start ≠ id (next start) := by
  obtain ⟨s,p,⟨header,body,source,comment,scan⟩,read,runs⟩ := ok
  obtain ⟨ascii,seen,lossless⟩ := AsyncSourceText.lex_lossless scan
  obtain ⟨located,fst,snd⟩ := parsed read
  rw [text_iff.mp runs.1.returned] at fst
  rw [text_iff.mp runs.2.returned] at snd
  exact ⟨header,body,s,p,source,comment,ascii,seen,lossless,read,located,fst,snd,runs,by decide⟩

end JsProof.Test262.SmClassText
