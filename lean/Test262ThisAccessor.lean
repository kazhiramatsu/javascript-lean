import Test262ThisAccessorRead

/-!
Either mode is checked using its own effective strictness. An accepted read keeps all heap nodes and bindings. A successful write changes the global x binding, preserves the object descriptor graph and uses the original object as receiver. Numeric traces preserve each intermediate boxing effect.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisAccessor
open GeneratorMeta (V key ascii num str flag unpack repack)
open ObjectBox (World Brand realm put initial)
open Objects (ObjectId Object Descriptor Key)
open Objects.ArrayCallback (BindsThis bindThis bindThis_iff)
open Values (Text)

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

theorem pass_strict {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : succeeds true p = true) : Pass true (script true raw) := by
  obtain ⟨last,run⟩ := succeeds_iff.mp ok
  exact ⟨ts,p,last,lexedWith lex bind comment tokens true,parsed,run⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ succeeds strict p = true := by
  obtain ⟨ts,p,last,tokens,parsed,steps⟩ := ok
  exact ⟨ts,p,tokens,parsed,succeeds_iff.mpr ⟨last,steps⟩⟩


theorem Pass.observes (ok : Pass strict src) :
    ∃ ts p t, LexedWith lex strict src ts ∧ readProgram ts = some (p,[]) ∧
      Runs strict p t ∧ run strict p = some t := by
  obtain ⟨ts,p,t,tokens,read,done⟩ := ok
  exact ⟨ts,p,t,tokens,consumed read,done,run_iff.mpr done⟩

theorem Runs.setter (ok : Runs strict p t) (set : p.client = .own source (.write old input) guarded) :
    ∃ s, setup source (.write old input) = some s ∧
      ObjectBox.lookup s.heap "x" = some (num old) ∧
      ObjectBox.lookup t "x" = some (.object s.owner) ∧
      t.nodes = s.heap.nodes ∧
      (∀ fallback, Objects.Set
        (handler fallback (p.mode strict) s.fn (.write old input)) s.heap s.owner
          (key "foo") (num input) (.object s.owner) 1 (.normal true,t)) := by
  rw [Runs,set] at ok
  obtain ⟨ordinary,s,setupEq,effect⟩ := ok
  obtain ⟨exactStep,stable,before,after,_⟩ := mutation setupEq ordinary (p.mode strict)
  have heap := (Option.some.inj ((observed effect).symm.trans (observed exactStep)))
  have eq := congrArg Prod.snd heap
  refine ⟨s,setupEq,before,(effect unused).2,?_,fun f => (effect f).1⟩
  change t = change s (.write old input) at eq
  rw [eq]
  exact stable

theorem Runs.getter (ok : Runs strict p t) (get : p.client = .own source .read guarded) :
    ∃ s, setup source .read = some s ∧ t = s.heap ∧
      ∀ fallback, Objects.Get (handler fallback (p.mode strict) s.fn .read)
        s.heap s.owner (key "foo") (.object s.owner) 1 (.normal (.object s.owner),t) := by
  rw [Runs,get] at ok
  obtain ⟨ordinary,s,setupEq,effect⟩ := ok
  have exactStep := original setupEq ordinary (p.mode strict)
  have heap := Option.some.inj ((observed effect).symm.trans (observed exactStep))
  exact ⟨s,setupEq,congrArg Prod.snd heap,effect⟩

theorem Runs.numeric (ok : Runs strict p t) (branch : p.client = .numeric first rest) :
    ∃ s u, setup .prototype .read = some s ∧
      Numeric s.fn (p.mode strict) s.heap first u ∧ Operations s.fn (p.mode strict) u rest t := by
  rw [Runs,branch] at ok
  obtain ⟨s,ready,steps⟩ := ok
  cases steps with
  | next one many => exact ⟨s,_,ready,one,many⟩

end JsProof.Test262.ThisAccessor
