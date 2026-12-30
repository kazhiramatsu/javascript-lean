import ObjectIntlArrayJoin

/-!
OrdinaryToPrimitive with the string hint reads Array.prototype.toString.
That call performs another Get for join, with the original array as
receiver. A Symbol.toPrimitive lookup cannot be omitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Vector
open Values (Text)
open Record (string)

def dispatch : ArrayJoin.Dispatch Unit where
  base := base
  callable _ fn := decide (fn = .object 2)
  intrinsic := .object 0
  call h fn self args :=
    match fn,self,args with
    | .object 2,.object 4,[] =>
      (ArrayJoin.invoke joinOps h (.object 4) .undef 10).map (Outcome.map string)
    | _,_,_ => none

def convertOps : Conversion.Operations Unit where
  get h i k := get Coercion.reject h i k (.object i) 3
  callable _ fn := decide (fn = .object 3)
  call h fn self args :=
    match fn,self,args with
    | .object 3,.object 4,[] => ArrayJoin.stringify dispatch h (.object 4)
    | _,_,_ => none

def ops (id : SymbolId) : Strings.Ops Unit :=
  ⟨Range.codec,convertOps,id,fun _ _ => none⟩

variable {xs : List Text} {h : Store}

theorem stringifies (layout : Layout xs h) (ok : allowed xs = true) :
    ArrayJoin.Stringifies dispatch h (.object 4) (.normal (string (joined xs)),h) := by
  have method : Get Coercion.reject h 4 ArrayJoin.joinKey (.object 4) 2
      (.normal (.object 2),h) :=
    ArrayCallback.Dense.inherited _ (by decide) (by decide) (fits ok) layout.literal
      layout.parent (w:=true) (e:=false) (c:=true) rfl
  have call : ArrayJoin.invoke joinOps h (.object 4) .undef 10 = some (.normal (joined xs),h) :=
    ArrayJoin.invoke_iff.mpr ⟨_,joined_correct layout ok,of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1⟩
  refine .dispatch (i:=4) (t:=h) rfl (get_iff.mp method) ?_
  change (ArrayJoin.invoke joinOps h (.object 4) .undef 10).map (Outcome.map string) = _
  rw [call]
  rfl

theorem converted (layout : Layout xs h) (ok : allowed xs = true) (id : SymbolId) :
    Conversion.Exotic.FromObject convertOps id h 4 (some .string)
      (.normal (string (joined xs)),h) := by
  have sym : Get Coercion.reject h 4 (.symbol id) (.object 4) 3 (.normal .undef,h) :=
    ⟨none,.parent layout.literal
      (ArrayCallback.Dense.absent rfl (by intro eq; cases eq) (fits ok)) rfl
      (.parent layout.parent rfl rfl (.missing layout.quiet rfl rfl)),.absent⟩
  have text : Get Coercion.reject h 4 Conversion.toStringKey (.object 4) 3
      (.normal (.object 3),h) :=
    ⟨some ⟨1,.data (.object 3) true false true⟩,.parent layout.literal
      (ArrayCallback.Dense.absent (by decide) (by decide) (fits ok)) rfl
      (.own layout.parent rfl),.data⟩
  exact .fallback (get_iff.mp sym) rfl (.immediate
    (.called (get_iff.mp text) rfl (out:=(.normal (string (joined xs)),h))
      (ArrayJoin.stringify_iff.mpr (stringifies layout ok))))

theorem coerced (layout : Layout xs h) (ok : allowed xs = true)
    (well : Strings.allowed (joined xs) = true) (id : SymbolId) :
    Strings.Coerced (ops id) h (.object 4) .string Range.codec.asText (.normal (joined xs),h) := by
  refine .value (x:=string (joined xs)) (converted layout ok id) ?_
  change (do let x ← some (joined xs); if Strings.allowed x then some (Completion.normal x) else none) = _
  dsimp only [Option.bind,Bind.bind]
  rw [well]
  rfl

end JsProof.Objects.Intl.Options.Vector
