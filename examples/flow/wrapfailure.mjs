export function wrapFailure(x) {
  try {
    null.missing;
  } catch (original) {
    const wrapped = new TypeError("input", { cause: original });
    wrapped.input = x;
    try {
      throw wrapped;
    } catch (error) {
      if (error === wrapped && Error.isError(error.cause) && error.cause instanceof TypeError) {
        return error;
      }
      return null;
    }
  }
}
