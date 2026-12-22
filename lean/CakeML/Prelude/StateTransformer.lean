namespace state_transformer

/- HOL4: state_transformer$UNIT (x:'b) = λ(s:'a). (x, s) -/
def UNIT (x : β) (s : α) : β × α := (x, s)

end state_transformer
