import Test262ForOfUsingRead

/-!
Draft-only source profile. The strict Boolean records whether the
Test262 Script prologue is inserted. Modules are intrinsically strict
and consume the unprefixed source. The complete grammar admits no
dependencies, exports, dynamic imports or additional callbacks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Using
def Pass (g : Goal) (strict : Bool) (source : String) : Prop :=
  (g = .asyncModule → strict = false) ∧
  ∃ header body ts p,
    source = script strict (header ++ body) ∧ headerOK header = true ∧
    AsyncFromSync.lexAll body = .ok ts ∧ Runtime.Lex.Scanned false false (bytes body) ts ∧
    parse g ts = some p ∧ Verified g p

def ModulePass (source : String) : Prop := Pass .asyncModule false source

theorem pass_both {g} {raw header body : String} {ts p}
    (ordinary : g ≠ .asyncModule)
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : AsyncFromSync.lexAll body = .ok ts) (parsed : parse g ts = some p)
    (ok : check g p = true) (strict : Bool) : Pass g strict (script strict raw) :=
  ⟨fun impossible => False.elim (ordinary impossible),header,body,ts,p,
    congrArg (script strict) bind,comment,tokens,AsyncFromSync.scanned tokens,
    parsed,(check_iff ..).mp ok⟩

theorem pass_module {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : AsyncFromSync.lexAll body = .ok ts) (parsed : parse .asyncModule ts = some p)
    (ok : check .asyncModule p = true) : ModulePass raw :=
  ⟨fun _ => rfl,header,body,ts,p,bind,comment,tokens,
    AsyncFromSync.scanned tokens,parsed,(check_iff ..).mp ok⟩

theorem replay {g strict source} (ok : Pass g strict source) :
    ∃ ts p, LexedWith AsyncFromSync.lexAll strict source ts ∧ parse g ts = some p ∧
      check g p = true := by
  obtain ⟨_,header,body,ts,p,bind,comment,tokens,_,parsed,verified⟩ := ok
  exact ⟨ts,p,⟨header,body,bind,comment,tokens⟩,parsed,(check_iff ..).mpr verified⟩

theorem covered {strict source} (ok : Pass .asyncScript strict source) :
    ∃ ts, LexedWith AsyncFromSync.lexAll strict source ts ∧
      parse .asyncScript ts = some .tdz ∧
      ∀ h old, head h old = some (.referenceError,h,[]) ∧ Done h old := by
  obtain ⟨ts,p,lexed,parsed,ran⟩ := replay ok
  cases p with
  | tdz =>
    obtain ⟨_,ref,done⟩ := (check_iff ..).mp ran
    exact ⟨ts,lexed,parsed,fun h old => ⟨ref h old,done rfl h old⟩⟩
  | capture xs ys => exact False.elim (((check_iff ..).mp ran).1 rfl)

theorem after_await {source} (ok : ModulePass source) :
    ∃ ts xs t fs seen, LexedWith AsyncFromSync.lexAll false source ts ∧
      parse .asyncModule ts = some (.capture xs xs) ∧
      History .async [] initial xs t fs seen ∧ returns seen = xs ∧
      (flat seen).length = 3 ∧ fs.length = 3 ∧
      collectAt t (store 0 [] fs) 0 3 = Lexical.answers (xs.map value) := by
  obtain ⟨ts,p,lexed,parsed,ran⟩ := replay ok
  cases p with
  | tdz => exact False.elim (((check_iff ..).mp ran).1 rfl)
  | capture xs ys =>
    have seen := ((check_iff ..).mp ran).2
    obtain ⟨size,rfl⟩ := (observed_iff ..).mp seen
    obtain ⟨_,t,fs,visits,steps,saved⟩ := seen
    have resume := steps.effects.2.2.2
    have target : (flat visits).length = xs.length := resume
    exact ⟨ts,xs,t,fs,visits,lexed,parsed,steps,steps.effects.1,target.trans size,
      steps.count.trans size,saved.symm⟩

end JsProof.Test262.ForOf.Using
