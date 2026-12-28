import Test262RegExpTextEvents

/-! Primitive String method lookup precedes regular expression
allocation. GetMethod on the new argument uses the appropriate
symbol. Its receiver and sole argument are passed through unchanged. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpText
open Objects
open Values (Text)
open StringScripts (World State getter)
open Strings.Protocol.Pair (Method input)
open RegExpCursor (Context)
open RegExpSetSite (Literal)
open RegExpItems (driver)

def native (m : Method) (c : Context) (flags : Text) (h : World) (arg : Objects.Value) :
    Option (Outcome State Objects.Value) :=
  let d := driver c flags
  match m with
  | .matching => RegExpUnicode.array d h c.id arg
  | .search => Objects.RegExpQuery.run (RegExpUnicode.library d).exec h (.object c.id) arg

def bridge (m : Method) (c : Context) (flags : Text) : Strings.Protocol.Ops State where
  symbol := StringEdition.symbol
  primitiveGet := fun _ _ _ => none
  strings := {RegExpSteps.ops.strings with
    conversion.get := fun h i k => Objects.get getter h i k (.object i) 3
    conversion.callable := fun _ fn => decide (fn = .object (hookId m))
    conversion.call := fun h fn recv args =>
      if fn = .object (hookId m) ∧ recv = .object c.id then
        match args with
        | [v] => native m c flags h v
        | _ => none
      else none}

def hook (m : Method) (c : Context) : RegExpMatch.Lookup :=
  ⟨c.id,symbol m,.object (hookId m)⟩

theorem delivered (read : (hook m c).Read t)
    (hit : native m c flags t (.primitive (.text s)) = some (.normal v,u))
    (ed : Strings.Protocol.Edition) :
    Strings.Protocol.Executed ed (bridge m c flags) (input m s c.id) t (.normal (some v),u) := by
  apply Strings.Protocol.Pair.returned m (fn := hookId m)
  · cases m <;> exact get_iff.mp read
  · exact decide_eq_true rfl
  · change (if Objects.Value.object (hookId m) = .object (hookId m) ∧
        Objects.Value.object c.id = .object c.id then native m c flags t (.primitive (.text s))
        else none) = _
    rw [ite_eq_left (And.intro rfl rfl)]
    exact hit

def installed (h : World) (m : Method) :=
  decide (search h 13 (PrimitiveHome.key (name m)) 3 =
    some (some ⟨13,BoxedBrand.link (methodId m)⟩))

theorem found (ok : installed h m = true) (s : Text) : Found h m s :=
  ⟨rfl,_,search_iff.mpr (of_decide_eq_true ok),.data⟩

def invoke (m : Method) (x : Literal) (arg : Input) (h : World) :
    Option (Objects.Value × World) := do
  let s ← value h arg
  if installed h m then
    let (c,t) ← create h x
    if (hook m c).check t then
      let (.normal v,u) ← native m c x.flags t (.primitive (.text s)) | none
      return (v,u)
    else none
  else none

def Called (m : Method) (x : Literal) (arg : Input) (h : World) (v : Objects.Value)
    (u : World) :=
  ∃ s c t, Evaluated h arg s ∧ Found h m s ∧ Created h x c t ∧ (hook m c).Read t ∧
    native m c x.flags t (.primitive (.text s)) = some (.normal v,u) ∧
    ∀ ed, Strings.Protocol.Executed ed (bridge m c x.flags) (input m s c.id)
      t (.normal (some v),u)

theorem called (ok : invoke m x arg h = some (v,u)) : Called m x arg h v u := by
  obtain ⟨s,evaluatedArg,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next member =>
    obtain ⟨⟨c,t⟩,made,rest⟩ := Assign.bind_some_iff.mp rest
    dsimp only at rest
    split at rest
    next resolved =>
      obtain ⟨⟨result,w⟩,ran,done⟩ := Assign.bind_some_iff.mp rest
      cases result with
      | normal val =>
        cases done
        have base := RegExpMatch.Lookup.read resolved
        exact ⟨s,c,t,evaluated evaluatedArg,found member s,created made,
          base,ran,delivered base ran⟩
      | _ => cases done
    next => cases rest
  next => cases rest

end JsProof.Test262.RegExpText
