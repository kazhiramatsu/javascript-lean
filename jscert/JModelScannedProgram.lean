import JModelAsyncMachine
import Test262NumeralLex

/-!
A finite relational scan supplies its own token budget. This lets a
source-level statement quantify over a completed scan without assuming a
particular implementation bound. For a concrete source the replay checks
the actual lexer bound independently. Both yield the same tokens.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ScannedProgram
open Test262 Numeral.Scanner.Stream
open Flow.Linear (Code machine)
open AsyncMachine (Ends)

abbrev Reader := Bool → Char → Runtime.Input → Option (Runtime.Lex.Part × Runtime.Input)
variable {r : Reader} {line : Bool} {cs : Runtime.Input} {ts : Runtime.Tokens}
  {P S A : Type} {p : P} {s t : S} {a : A} {f : Runtime.Tokens → Option P}
  {strict : Bool} {src body : String} {n : Nat}

theorem budget : Scanned r line cs ts ↔ ∃ fuel, scan r fuel line cs = some ts := by
  constructor
  · intro ok
    induction ok with
    | done => exact ⟨1,rfl⟩
    | step token _ ih =>
      obtain ⟨fuel,more⟩ := ih
      refine ⟨fuel+1,?_⟩
      rw [scan,token]
      simp only [Bind.bind,Option.bind,more]
      rfl
  · rintro ⟨_,passed⟩
    exact Numeral.Scanner.Stream.sound passed

def parse (r : Reader) (f : Runtime.Tokens → Option P) (n : Nat) (body : String) :
    Code S P :=
  Flow.Linear.fetch (scan r n false (bytes body)) fun tokens =>
    Flow.Linear.fetch (f tokens) Flow.Plan.done

theorem parsed :
    Ends (parse r f n body) s p t ↔
    ∃ tokens, scan r n false (bytes body) = some tokens ∧ f tokens = some p ∧ s = t := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,parse,Flow.Linear.lookup]
  constructor
  · intro run
    obtain ⟨u,lex,more⟩ := Objects.Assign.bind_some_iff.mp run
    rw [Flow.Linear.lookup] at more
    obtain ⟨v,read,done⟩ := Objects.Assign.bind_some_iff.mp more
    cases done
    exact ⟨u,lex,read,rfl⟩
  · rintro ⟨u,lex,read,rfl⟩
    rw [lex]
    change Flow.Linear.effect (Flow.Linear.fetch (f u) Flow.Plan.done) s = _
    rw [Flow.Linear.lookup,read]
    rfl

def File (r : Reader) (f : Runtime.Tokens → Option P) (ok : P → Prop)
    (strict : Bool) (src : String) : Prop :=
  ∃ header body n p, src = script strict (header ++ body) ∧ headerGrammar header = true ∧
    (∀ (S : Type) (s : S), Ends (parse r f n body) s p s) ∧ ok p

theorem file {original model : P → Prop} (same : ∀ p, original p ↔ model p) :
    (∃ head tail ts p, src = script strict (head ++ tail) ∧ headerOK head = true ∧
      Scanned r false (bytes tail) ts ∧ f ts = some p ∧ original p) ↔
    File r f model strict src := by
  constructor
  · rintro ⟨head,tail,ts,p,eq,h,lex,read,ok⟩
    obtain ⟨fuel,done⟩ := budget.mp lex
    exact ⟨head,tail,fuel,p,eq,(headerOK_eq head).symm.trans h,
      fun _ _ => parsed.mpr ⟨ts,done,read,rfl⟩,(same p).mp ok⟩
  · rintro ⟨head,tail,n,p,eq,h,run,ok⟩
    obtain ⟨ts,scan,read,_⟩ := parsed.mp (run Unit ())
    exact ⟨head,tail,ts,p,eq,(headerOK_eq head).trans h,Numeral.Scanner.Stream.sound scan,read,(same p).mpr ok⟩

theorem continue_with {ok : P → Prop} {next : P → Code S A}
    (read : File r f ok strict src) (run : ∀ p, ok p → Ends (next p) s a t) :
    ∃ header body n, src = script strict (header ++ body) ∧ headerGrammar header = true ∧
      Ends ((parse r f n body).bind next) s a t := by
  obtain ⟨head,tail,n,p,eq,h,lex,valid⟩ := read
  exact ⟨head,tail,n,eq,h,AsyncMachine.bind.mpr ⟨p,s,lex _ s,run p valid⟩⟩

theorem unique {m : Nat} {other : P} {u : S}
    (first : Ends (parse r f n body) s p t)
    (second : Ends (parse r f m body) s other u) : p = other ∧ t = u := by
  obtain ⟨xs,scan,read,rfl⟩ := parsed.mp first
  obtain ⟨ys,scan',read',rfl⟩ := parsed.mp second
  have eq := Scanned.unique (Numeral.Scanner.Stream.sound scan) (Numeral.Scanner.Stream.sound scan')
  subst ys
  exact ⟨Option.some.inj (read.symm.trans read'),rfl⟩

def Concrete (lexer : String → JsProof.Result Runtime.Tokens)
    (parser : Runtime.Tokens → Option P) (ok : P → Prop) (strict : Bool) (src : String) :=
  ∃ head body p, src = script strict (head ++ body) ∧ headerGrammar head = true ∧ ok p ∧
    ∀ (S A : Type) (s t : S) (a : A) (k : P → Code S A),
      Ends ((decode lexer parser body).bind k) s a t ↔ Ends (k p) s a t

theorem concrete {lexer : String → JsProof.Result Runtime.Tokens} {ok : P → Prop}
    (lex : LexedWith lexer strict src ts) (read : f ts = some p) (proof : ok p) :
    Concrete lexer f ok strict src := by
  obtain ⟨head,tail,eq,h,tokens⟩ := lex
  refine ⟨head,tail,p,eq,(headerOK_eq head).symm.trans h,proof,?_⟩
  intro S A s t a k
  have first : Ends (decode lexer f tail) s p s :=
    AsyncMachine.relation.mpr (decode_iff.mpr ⟨ts,tokens,read,rfl⟩)
  rw [AsyncMachine.bind]
  constructor
  · rintro ⟨q,w,got,more⟩
    obtain ⟨rfl,rfl⟩ := AsyncMachine.unique first got
    exact more
  · exact fun run => ⟨_,_,first,run⟩

end JsProof.JSCert.Registered.ScannedProgram
