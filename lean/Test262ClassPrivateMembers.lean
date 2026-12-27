import Test262ClassPrivateMembersExercise

/-!
Closed classes with an anonymous expression or declaration binding.
The check method's observations and private operation precede its
literal return. The outer SameValue is checked independently.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateMembers
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Legacy (Side)

def finish (p : Program) (a : Address) (h t : World) : Option World := do
  let fn ← Classes.publicMethod h a.receiver p.member.checkName
  ask (CompoundPrivate.applyCode fn a.receiver .undef t) p.result

def Program.run (_ : Bool) (p : Program) : Option World := do
  let (a,h) ← p.enter
  guard (p.checks.all (check h a.receiver))
  let t ← exercise p.member h a p.argument p.expected
  finish p a h t

def Program.check (strict : Bool) (p : Program) := (p.run strict).isSome
def Program.both (p : Program) := p.check false && p.check true

def Passed (_ : Bool) (p : Program) (t : World) :=
  ∃ a h, Installed p a h ∧ Verified h a.receiver p.checks ∧
    Performed p.member h a p.argument p.expected t ∧ p.returned = p.result

variable {strict : Bool} {p : Program} {a : Address} {h t u : World}

theorem finish_iff (entry : Installed p a h)
    (ok : Performed p.member h a p.argument p.expected t) :
    finish p a h t = some u ↔ p.returned = p.result ∧ t = u := by
  obtain ⟨_,fn,code,_,_,_,_,read,closed,_,_,_,_,_,_,tail⟩ := entry
  have kept : Classes.lookup fn t.extra.functions = some code := by rw [ok.kept.1,closed]
  have called : CompoundPrivate.applyCode fn a.receiver .undef t = some (.normal p.returned,t) :=
    by rw [CompoundPrivate.applyCode,Classes.lexical_receiver _ _ _ _ _ _ kept,tail];rfl
  rw [finish,read]
  change ask (CompoundPrivate.applyCode fn a.receiver .undef t) p.result = some u ↔ _
  rw [ask_iff,called]
  constructor
  · intro done
    have eq := Prod.mk.inj (Option.some.inj done)
    exact ⟨Objects.Completion.normal.inj eq.1,eq.2⟩
  · rintro ⟨eq,rfl⟩;rw [eq]

theorem run_iff : p.run strict = some h ↔ Passed strict p h := by
  constructor
  · intro ok
    obtain ⟨⟨a,t⟩,start,ok⟩ := unpack ok
    obtain ⟨_,checks,ok⟩ := unpack ok
    obtain ⟨_,tried,last⟩ := unpack ok
    have entry := enter_iff.mp start
    have ran := (exercise_iff entry).mp tried
    obtain ⟨eq,rfl⟩ := (finish_iff entry ran).mp last
    exact ⟨a,t,entry,verified_iff.mp (guarded checks),ran,eq⟩
  · rintro ⟨a,t,entry,checks,ran,eq⟩
    unfold Program.run
    exact repack (enter_iff.mpr entry)
      (repack (by rw [verified_iff.mpr checks];rfl) (repack ((exercise_iff entry).mpr ran)
        ((finish_iff entry ran).mpr ⟨eq,rfl⟩)))

theorem Passed.retained (ok : Passed strict p h) :
    ∃ a t fn, Installed p a t ∧ Classes.findSlot h a = some (p.member.slot fn) := by
  obtain ⟨a,t,entry,_,ran,_⟩ := ok
  obtain ⟨fn,_,slot,_⟩ := entry.member
  exact ⟨a,t,fn,entry,(ran.kept.2 a).trans slot⟩

theorem Passed.written {d : Datum} (ok : Passed strict p h)
    (write : p.member = .setter) (arg : p.argument = some d) :
    d = p.expected ∧ ∃ a t, Installed p a t ∧ ∀ call,
      Set call t a.receiver backing (.primitive d) (.object a.receiver)
        t.nodes.length (.normal true,h) ∧
      Get call h a.receiver backing (.object a.receiver)
        h.nodes.length (.normal (.primitive d),h) := by
  obtain ⟨a,t,entry,_,ran,_⟩ := ok
  rw [write,arg,Performed] at ran
  have eq := ran.1.readback ran.2
  exact ⟨eq,a,t,entry,fun call => ⟨ran.1.set call,by rw [eq];exact ran.2.get call⟩⟩

theorem check_iff : p.check strict = true ↔ ∃ last, Passed strict p last := by
  rw [Program.check]
  constructor
  · intro ok
    cases hit : p.run strict with
    | none => rw [hit] at ok; cases ok
    | some last => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨last,proof⟩
    rw [run_iff.mpr proof]; rfl

theorem Passed.unique {u : World} (a : Passed strict p h) (b : Passed strict p u) :
    h = u := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed strict p h

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check strict = true) : Pass strict (script strict src) := by
  obtain ⟨h,ok⟩ := check_iff.mp checked
  exact ⟨ts,p,h,lexedWith lexAll bind comment lex strict,read,ok⟩

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  rw [Program.both,Bool.and_eq_true] at checked
  cases mode with
  | false => exact pass bind comment lex read checked.1
  | true => exact pass bind comment lex read checked.2
end JsProof.Test262.ClassPrivateMembers
