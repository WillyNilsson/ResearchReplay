from continuum import all_labels, binary

print("x binary distinct")
for i in range(51):
    x = i / 50
    r = x / (1 - x) if x < 1 else 0
    z = x * x * (1 - x) ** 2
    print("%.2f %.8f %.8f" % (x, z * binary(r, Q=100), z * all_labels(r, Q=230)))
