import Test262SmClassInstalledClass
import Test262SmSuperOnceBase

/-!
Global var initialization and every subsequent write use ordinary Set. Each new expression constructs a fresh receiver, reads the selected constructor's prototype and applies the original constructor body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassInstalled
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held)

open SmClassPrototype (same endCheck verify verify_iff deep deep_iff)

def write (h : Store) (s : Slot) (b : Bool) : Option Store := do
  let (.normal _,t) ← SmSuperOnce.body (key s.cell) (flag b) globalId h | none
  pure t

abbrev Written (h : Store) (s : Slot) (b : Bool) :=
  SmSuperOnce.Write (key s.cell) (flag b) h globalId

theorem write_iff {h s b t} : write h s b = some t ↔ Written h s b t := by
  constructor
  · intro ok
    obtain ⟨_,out,done⟩ := unpack ok
    obtain ⟨_,written,rfl⟩ := SmSuperOnce.body_iff.mp out
    cases done
    exact written
  · intro w
    exact repack (SmSuperOnce.body_iff.mpr ⟨_,w,rfl⟩) rfl

def reset (h : Store) : List Slot → Option Store
  | [] => some h
  | s::ss => do reset (← write h s false) ss

inductive Reset : Store → List Slot → Store → Prop
  | nil : Reset h [] h
  | next : Written h s false t → Reset t ss u → Reset h (s::ss) u

theorem reset_iff {h ss t} : reset h ss = some t ↔ Reset h ss t := by
  constructor
  · induction ss generalizing h with
    | nil => intro ok;cases ok;exact .nil
    | cons s ss ih =>
      intro ok
      obtain ⟨_,written,rest⟩ := unpack ok
      exact .next (write_iff.mp written) (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | next written _ ih => exact repack (write_iff.mpr written) ih

def byIndex : Nat → List Bool → Option Bool
  | 0,x::_ => some x
  | n+1,_::xs => byIndex n xs
  | _,[] => none

def Code.lookup (code : Code) (s : Slot) := byIndex s.offset code.flags

def body (b : Bool) : FunctionNew.Base.Body Unit :=
  fun _ => SmSuperOnce.body (key Slot.ctor.cell) (flag b) globalId

def construct (code : Code) (h : Store) (c : Nat) : Option (Nat × Store) := do
  let b ← code.lookup .ctor
  let (.normal (.object i),t) ← FunctionNew.Base.construct deny (body b) 0 c h.nodes.length h | none
  pure (i,t)

def Constructed (code : Code) (h : Store) (c x : Nat) (t : Store) :=
  ∃ b, code.lookup .ctor = some b ∧
    FunctionNew.Base.Constructed deny (body b) 0 c h.nodes.length h (.normal (.object x),t)

theorem construct_iff {code h c x t} :
    construct code h c = some (x,t) ↔ Constructed code h c x t := by
  constructor
  · intro ok
    obtain ⟨b,chosen,ok⟩ := unpack ok
    obtain ⟨⟨v,w⟩,run,done⟩ := unpack ok
    cases v with
    | normal v =>
      cases v with
      | object p =>
        cases done
        exact ⟨_,chosen,FunctionNew.Base.construct_iff.mp run⟩
      | _ => cases done
    | _ => cases done
  · rintro ⟨_,chosen,built⟩
    exact repack chosen (repack (FunctionNew.Base.construct_iff.mpr built) rfl)

theorem Constructed.effects {code h c x t} (ok : Constructed code h c x t) :
    ∃ proto u b, code.lookup .ctor = some b ∧
      Get deny h c (key "prototype") (.object c) h.nodes.length (.normal proto,h) ∧
      h.allocate (FunctionNew.Base.fresh 0 proto) = (x,u) ∧
      h.node x = none ∧ u.node x = some (FunctionNew.Base.fresh 0 proto) ∧ Written u .ctor b t := by
  obtain ⟨b,chosen,built⟩ := ok
  generalize eq : ((.normal (.object x) : Objects.Completion V),t) = result at built
  cases built with
  | entered read alloc act =>
    obtain ⟨_,effect,rfl⟩ := SmSuperOnce.body_iff.mp act
    cases eq
    cases SmSuperDispatch.unchanged read
    have fresh := FunctionNew.Base.entered_at alloc
    exact ⟨_,_,b,chosen,read,alloc,fresh.1,fresh.2.1,effect⟩
  | _ => cases eq

end JsProof.Test262.SmClassInstalled
