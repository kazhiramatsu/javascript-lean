import Test262Properties

/-! Additional method signatures. Mandatory parameter counts use the
2026 edition. Keep later draft entries out of both annual tables. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.MethodExtensions
open Properties

-- 2026 §§23.1.2.2, 25.5.1, 25.5.3
def arrayJSON : Table :=
  [⟨["Array"],"fromAsync","fromAsync",1⟩, ⟨["JSON"],"isRawJSON","isRawJSON",1⟩,
   ⟨["JSON"],"rawJSON","rawJSON",1⟩]

-- 2026 §§20.5.2.1, 21.3.2.34, 23.3
def edition26 : Table :=
  arrayJSON ++ [
    ⟨["Error"],"isError","isError",1⟩,
    ⟨["Math"],"sumPrecise","sumPrecise",1⟩,
    ⟨["Uint8Array"],"fromBase64","fromBase64",1⟩,
    ⟨["Uint8Array"],"fromHex","fromHex",1⟩,
    ⟨["Uint8Array","prototype"],"setFromBase64","setFromBase64",1⟩,
    ⟨["Uint8Array","prototype"],"setFromHex","setFromHex",1⟩,
    ⟨["Uint8Array","prototype"],"toBase64","toBase64",0⟩,
    ⟨["Uint8Array","prototype"],"toHex","toHex",0⟩]

-- 2027 draft §25.4.12
def pause : Table := [⟨["Atomics"],"pause","pause",0⟩]

end JsProof.Test262.MethodExtensions
