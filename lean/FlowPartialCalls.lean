import FlowPartialFile

/-!
Modular proof by simultaneous recursion. Each body may use all named
contracts on calls whose actual arguments meet their preconditions.
The continuation sees only the promised postcondition, with the caller's
context restored. Loop back edges and other request forms may use an
additional closed invariant.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Partial
open Conditions

abbrev Invariant := Summary World Request Reply

def empty : Invariant := ⟨fun _ _ => False,fun _ _ _ _ => False⟩

def calls (m : Module) (cs : Contracts) (extra : Invariant := empty) : Invariant where
  pre q s := match q with
    | .invoke id r args => ∃ fn c, Module.functionAt m id = some fn ∧
        contractAt cs id = some c ∧ c.pre s.heap r args
    | _ => extra.pre q s
  post q s := match q with
    | .invoke id r args => fun out t =>
        ∀ c, contractAt cs id = some c → c.ensures s r args out t
    | _ => extra.post q s

def Body (m : Module) (cs : Contracts) (a : Invariant) (fn : Decl) (c : Contract) :=
  ∀ h r args, c.pre h r args →
    Local (guarded m cs) (calls m cs a) (code m fn) (target c h r args)
      (Conditions.start fn h r args)

inductive Rows (m : Module) (cs : Contracts) (a : Invariant) : Module → Contracts → Prop where
  | nil : Rows m cs a [] []
  | cons {fn : Decl} {c : Contract} {fs : Module} {ds : Contracts} :
      c.name = fn.name → c.live m → Body m cs a fn c →
      Rows m cs a fs ds → Rows m cs a (fn :: fs) (c :: ds)

variable {m fs : Module} {cs ds : Contracts} {fn : Decl} {c : Contract}
  {id : Nat} {s : World} {r : Val} {args : List Val} {a : Invariant}
  {post : Post World Reply}

theorem Rows.names (rows : Rows m cs a fs ds) : ds.map Contract.name = fs.map Decl.name := by
  induction rows with
  | nil => rfl
  | cons named _ _ _ ih => rw [List.map_cons,List.map_cons,named,ih]

theorem Rows.lookup {i : Nat} (rows : Rows m cs a fs ds) (found : Module.entryAt fs i = some fn) :
    ∃ d, Module.entryAt ds i = some d ∧ d.name = fn.name ∧ d.live m ∧ Body m cs a fn d := by
  induction rows generalizing i with
  | nil => cases found
  | cons named live proof _ ih =>
    cases i with
    | zero => cases found; exact ⟨_,rfl,named,live,proof⟩
    | succ => exact ih found

theorem Rows.atSlot (rows : Rows m cs a m cs) (found : Module.functionAt m id = some fn) :
    ∃ d, contractAt cs id = some d ∧ d.name = fn.name ∧ d.live m ∧ Body m cs a fn d := by
  cases id with
  | zero => cases found
  | succ i => exact rows.lookup (i := i) found

/-- A single local obligation for a direct or dynamically resolved call.
The caller must establish the selected contract in the current heap. -/
theorem call (found : Module.functionAt m id = some fn) (listed : contractAt cs id = some c)
    (named : c.name = fn.name) (pre : c.pre s.heap r args)
    (next : ∀ out t, c.ensures s r args out t → post out t) :
    Local (guarded m cs) (calls m cs a) (entryCall id r args) post s :=
  ⟨(permit_iff found listed named).mpr pre,⟨fn,c,found,listed,pre⟩,
    fun out t yes => next out t (yes c listed)⟩

theorem Rows.closed (rows : Rows m cs a m cs)
    (other : ∀ q s, a.pre q s →
      Local (guarded m cs) (calls m cs a) (Flow.expand m q) (a.post q s) s) :
    Closed (guarded m cs) (calls m cs a) := by
  intro q s pre
  cases q with
  | invoke id r args =>
    obtain ⟨fn,c,found,listed,ok⟩ := pre
    obtain ⟨d,hit,_,_,proof⟩ := rows.atSlot found
    cases Option.some.inj (hit.symm.trans listed)
    change Local _ _ (Flow.expand m (.invoke id r args)) _ _
    rw [Flow.expand,found]
    dsimp only
    unfold functionBody Act.enter
    apply Local.bind_iff.mpr
    apply (proof s.heap r args ok).consequence
    intro out t result
    intro actual eq
    cases Option.some.inj (hit.symm.trans eq)
    exact ⟨result,rfl,rfl⟩
  | _ => exact other _ _ pre

theorem Rows.withInvariant (rows : Rows m cs a m cs) (nonempty : m ≠ [])
    (distinct : (m.map Decl.name).Nodup)
    (other : ∀ q s, a.pre q s →
      Local (guarded m cs) (calls m cs a) (Flow.expand m q) (a.post q s) s) :
    Checked m cs := by
  refine ⟨nonempty,rows.names,rows.names.symm ▸ distinct,?_⟩
  intro i d found
  obtain ⟨contract,listed,named,live,_⟩ := rows.atSlot found
  refine ⟨_,listed,named,live,?_⟩
  intro s recv xs pre
  exact sound (rows.closed other) (call found listed named pre (fun _ _ yes => yes))

theorem Rows.checked (rows : Rows m cs empty m cs) (nonempty : m ≠ [])
    (distinct : (m.map Decl.name).Nodup) : Checked m cs :=
  rows.withInvariant nonempty distinct (fun _ _ no => False.elim no)

end JsProof.Flow.Partial
