import Test262LiteralMethodScript

/-!
The ordinary reader checks both modes. Identifier shorthand involving let or yield, yield references in parameters and the detached method experiments are admitted only by the non-strict reader. The two Script profiles share the same interpreter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralMethod
def succeeds (strict : Bool) (p : Program) := (run strict p).isSome

def check (p : Program) := succeeds false p && succeeds true p

def Effects (p : Program) := ∀ strict, ∃ last, Runs strict p last

theorem succeeds_iff {p mode} : succeeds mode p = true ↔ ∃ last, Runs mode p last := by
  constructor
  · intro ok
    cases result : run mode p with
    | none => rw [succeeds,result] at ok; cases ok
    | some last => exact ⟨last,run_iff.mp result⟩
  · rintro ⟨last,ok⟩
    rw [succeeds,run_iff.mpr ok]; rfl

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨a,b⟩ mode
    cases mode
    · exact succeeds_iff.mp a
    · exact succeeds_iff.mp b
  · intro ok
    exact ⟨succeeds_iff.mpr (ok false),succeeds_iff.mpr (ok true)⟩

def Pass (strict : Bool) (src : String) :=
  ∃ ts p last, LexedWith lex strict src ts ∧ parse ts = some p ∧ Runs strict p last

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) := by
  obtain ⟨last,run⟩ := (check_iff p).mp ok strict
  exact ⟨ts,p,last,lexedWith lex bind comment tokens strict,parsed,run⟩

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : succeeds false p = true) : Pass false (script false raw) := by
  obtain ⟨last,run⟩ := succeeds_iff.mp ok
  exact ⟨ts,p,last,lexedWith lex bind comment tokens false,parsed,run⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ succeeds strict p = true := by
  obtain ⟨ts,p,last,tokens,parsed,steps⟩ := ok
  exact ⟨ts,p,tokens,parsed,succeeds_iff.mpr ⟨last,steps⟩⟩


theorem strict_rejected {p} (onlyLoose : p.looseOnly = true) :
    succeeds true p = false := by
  unfold succeeds run
  rw [reserved p onlyLoose]
  rfl

theorem observed_twice {k n a b r mode} (admitted : k.staticForm = true)
    (ok : Runs mode (.staticBlock (.reference k n a b)) r) :
    read r.heap "fromParam" = some (GeneratorMeta.num n) ∧
    read r.heap "fromBody" = some (GeneratorMeta.num n) ∧
    GeneratorMeta.num n = GeneratorMeta.num a ∧ GeneratorMeta.num n = GeneratorMeta.num b := by
  have yes : block (.reference k n a b) = some r := ok.2.1
  have same := captured k admitted n a b
  rw [yes,Option.map_some] at same
  have eq := Prod.mk.inj (Option.some.inj same)
  have answer : r.probes = _ := (Prod.mk.inj eq.2).2
  have all := ok.2.2
  rw [answer] at all
  exact ⟨eq.1,(Prod.mk.inj eq.2).1,all _ (.head _),all _ (.tail _ (.head _))⟩

theorem identity {mode useDefault value want r}
    (ok : Runs mode (.yieldParameter useDefault value want) r) : value = want := by
  have ran : parameter mode useDefault value want = some r := ok.2.1
  have seen : (parameter mode useDefault value want).map Result.probes =
      some [.same (.primitive (.text value)) (.primitive (.text want))] := by
    cases useDefault <;> rfl
  rw [ran,Option.map_some] at seen
  have all := ok.2.2
  rw [Option.some.inj seen] at all
  have eq : Objects.Value.primitive (.text value) = .primitive (.text want) := all _ (.head _)
  exact Values.Datum.text.inj (Objects.Value.primitive.inj eq)

theorem receiver_answer (gen strict global : Bool) :
    succeeds false (.detached gen strict global) = (strict != global) := by
  cases gen <;> cases strict <;> cases global <;> rfl

end JsProof.Test262.LiteralMethod
